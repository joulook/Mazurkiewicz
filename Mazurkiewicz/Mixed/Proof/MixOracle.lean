import Mazurkiewicz.Mixed.Proof.MixWitness
import Mazurkiewicz.Mixed.Proof.ExecX
import Mazurkiewicz.Mixed.Proof.P2PDefs

/-!
# Mixed with ordered messages per model: an operational oracle

Evaluation (`#eval`), not proof. An interleaving semantics that does not use the consistency test
of the model (`consMixB`, `consSCB`, conditions (b), (c)): every interleaving of the threads is
run depth-first, without state merging.

* Memory is SC by construction: a read returns the last write of its location, a write is placed
  last in `co`. An exclusive read and the exclusive write that follows it in its thread are one
  atomic move.
* **Delivery rule.** A receive `e` may take an unread send `s` that matches it (same model,
  destination `e.tid`, value satisfying the predicate of `e`) if no other unread send `s'` that
  matches `e` is before `s` in the order of the model: for `asyn` and `mbox` never; for `p2p` if
  `s'` has the thread of `s` and a smaller index; for `cd` if `s'` is causally before `s` in the
  graph built so far (`Config.porfB`). A non-blocking receive may also return `⊥`. A blocking
  receive without a deliverable send does not move.
* A state in which no thread moves is terminal; its graph is recorded by a signature: events in
  thread order with their sources and outcomes, and the `co` list of every written location. The
  count is the number of distinct signatures.

Shared with the explorer: the graph operations (`Config.add`, `maxWrite`, `trace`, `nextEv`),
`Ev.Matches` and `porfStep`.
-/

set_option linter.style.longLine false

namespace Mixed.Pf.MixOracle

open Mixed.Pf
open Must (VPred)

variable {Q : Type} [DecidableEq Q] [Membership Val Q] [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

/-- The unread sends, in insertion order. -/
def unread (c : Config Q) : List (Ev Q) :=
  c.order.filter fun s => decide s.IsSend && c.order.all (fun r => decide (c.G.rf r ≠ some (.snd s)))

/-- `s'` is before `s` in the order of their model. -/
def before (c : Config Q) (s' s : Ev Q) : Bool :=
  (decide (s.SendOf .p2p) && decide (s'.tid = s.tid ∧ s'.idx < s.idx)) ||
    (decide (s.SendOf .cd) && c.porfB s' s)

/-- The delivery rule. -/
def deliverable (c : Config Q) (e s : Ev Q) : Bool :=
  decide (s.Matches e) && (unread c).all fun s' =>
    decide (s' = s) || !decide (s'.Matches e) || !before c s' s

/-- The configurations after one move of the event `e` (without the atomic write). -/
def stepEv (c : Config Q) (e : Ev Q) : List (Config Q) :=
  if decide e.IsRecv then
    ((unread c).filter (deliverable c e)).map (fun s => c.add e (some (.snd s)) none none) ++
      (if decide e.IsRecvNB then [c.add e (some .bot) none none] else [])
  else if decide e.IsND then (Must.ndList e.ndSet).map (fun v => c.add e none none (some v))
  else
    match e.lab.loc? with
    | some x => if decide (e.IsReadOf x) then [c.add e none (some (c.G.maxWrite x)) none]
      else [c.add e none none none]
    | none => [c.add e none none none]

/-- The moves of thread `t`; `ex` marks exclusive accesses. -/
def moves (ex : Tid → List (Option Val) → Bool) (P : Program Q) (c : Config Q) (t : Tid) :
    List (Config Q) :=
  match P.nextEv c.G t with
  | none => []
  | some e =>
    let cs := stepEv c e
    if ex t (c.G.trace P.init t) && decide e.IsRead then
      cs.map fun c' =>
        match P.nextEv c'.G t with
        | some w => if ex t (c'.G.trace P.init t) && decide w.IsWrite then c'.add w none none none
          else c'
        | none => c'
    else cs

/-- A source, short. -/
def srcS (c : Config Q) (e : Ev Q) : String :=
  let r := match c.G.rf e with
    | some .bot => "<-bot"
    | some (.snd s) => s!"<-{s.tid}.{s.idx}"
    | none => ""
  let m := match c.G.mrf e with
    | some .init => "<-init"
    | some (.w w) => s!"<-{w.tid}.{w.idx}"
    | none => ""
  let o := match c.G.nd e with
    | some v => s!"={v}"
    | none => ""
  r ++ m ++ o

/-- The written locations of a configuration, sorted. -/
def wLocsC (c : Config Q) : List Loc :=
  ((c.order.filterMap fun e => if decide e.IsWrite then e.lab.loc? else none).eraseDups).mergeSort
    (· ≤ ·)

/-- The signature of a terminal configuration. -/
def sigOf (c : Config Q) : String :=
  let evs := c.order.mergeSort (fun a b => a.tid < b.tid || (a.tid == b.tid && a.idx ≤ b.idx))
  let co := (wLocsC c).map fun x =>
    s!"co{x}=" ++ ",".intercalate ((c.G.co x).map fun w => s!"{w.tid}.{w.idx}")
  " ".intercalate (evs.map fun e => s!"{e.tid}.{e.idx}{srcS c e}") ++ " | " ++ " ".intercalate co

/-- All interleavings, depth-first; terminal signatures are accumulated, and `"EXHAUSTED"` marks a
cut by the depth bound. -/
def run (ex : Tid → List (Option Val) → Bool) (P : Program Q) : ℕ → Config Q → List String →
    List String
  | 0, _, acc => "EXHAUSTED" :: acc
  | n + 1, c, acc =>
    let succs := P.threads.flatMap (moves ex P c)
    if succs.isEmpty then sigOf c :: acc else succs.foldl (fun acc c' => run ex P n c' acc) acc

/-- The number of distinct terminal graphs of a program with exclusive accesses, and whether the
depth bound cut a run. -/
def countX (P : XProg Q) : Nat × Bool :=
  let l := run P.ex P.toProgram 40 Config.init []
  ((l.filter (· != "EXHAUSTED")).eraseDups.length, l.contains "EXHAUSTED")

open MixWitness in
/-- The table: oracle count against the hand-derived number. -/
def tableO : List String :=
  (plainW ++ exclW).map fun (n, P, h) =>
    let r := countX P
    s!"{n}: oracle {r.1} cut {r.2} hand {h} {if r.1 == h && !r.2 then "EQUAL" else "DIFFERENT"}"

#eval show IO Unit from do
  for l in tableO do IO.println l
  IO.println s!"oracle rows {tableO.length}, different {(tableO.filter (fun x => x.endsWith "DIFFERENT")).length}"

end Mixed.Pf.MixOracle
