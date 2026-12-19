import Mazurkiewicz.Mixed.Proof.MixOracle
import Mazurkiewicz.Mixed.Proof.MboxExec

/-!
# Mailbox messages: witness programs, an oracle, and runs of the explorers

Evaluation (run by `MboxOracleRun.lean`), not proof. The oracle does not use any consistency test
of a model.

* **Operational mailbox** (`timeRule`): the interleaving semantics of `MixOracle.lean`, in which a
  mailbox receive `e` may take an unread matching mailbox send `s` only if no unread mailbox send
  that matches `e` was executed before `s` (one queue per receiver, in execution order; a
  receive takes the first message of the queue that it accepts). `p2p` and `cd` keep the rules of
  `MixOracle.lean`, `asyn` is unordered.
* **Declarative mailbox condition** (`mboxOK`): the terminal graphs of the same interleaving
  semantics with unordered mailbox delivery, kept if some permutation `L` of the mailbox sends of
  the graph contains `hb = (po ∪ rf ∪ mrf ∪ co ∪ fr)⁺` between them and satisfies (b), (c) for
  `[S^mbox]; L; [S^mbox]`.
* **Explorers**: `exploreAllC` (programs without exclusive accesses) and `exploreAllEC`, with the
  selections `least`, `greatest`, `ctx`.

For each witness, the sets of graph signatures (`MixOracle.sigOf`) of the operational oracle, of
the declarative filter and of every explorer run are compared, and their size with the
hand-derived count.
-/

set_option linter.style.longLine false

namespace Mixed.Pf.MboxOracle

open Mixed.Pf MixWitness
open Must (VPred)

variable {Q : Type} [DecidableEq Q] [Membership Val Q] [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

/-! ### The interleaving semantics, with a delivery order as a parameter -/

/-- The position of an event in the execution order. -/
def pos (c : Config Q) (e : Ev Q) : Nat := c.order.idxOf e

/-- The operational mailbox order: executed earlier. -/
def timeRule (c : Config Q) (s' s : Ev Q) : Bool :=
  MixOracle.before c s' s ||
    (decide (s.SendOf .mbox) && decide (s'.SendOf .mbox) && decide (pos c s' < pos c s))

def deliverableF (bf : Config Q → Ev Q → Ev Q → Bool) (c : Config Q) (e s : Ev Q) : Bool :=
  decide (s.Matches e) && (MixOracle.unread c).all fun s' =>
    decide (s' = s) || !decide (s'.Matches e) || !bf c s' s

def stepEvF (bf : Config Q → Ev Q → Ev Q → Bool) (c : Config Q) (e : Ev Q) : List (Config Q) :=
  if decide e.IsRecv then
    ((MixOracle.unread c).filter (deliverableF bf c e)).map (fun s => c.add e (some (.snd s)) none none) ++
      (if decide e.IsRecvNB then [c.add e (some .bot) none none] else [])
  else MixOracle.stepEv c e

def movesF (bf : Config Q → Ev Q → Ev Q → Bool) (ex : Tid → List (Option Val) → Bool)
    (P : Program Q) (c : Config Q) (t : Tid) : List (Config Q) :=
  match P.nextEv c.G t with
  | none => []
  | some e =>
    let cs := stepEvF bf c e
    if ex t (c.G.trace P.init t) && decide e.IsRead then
      cs.map fun c' =>
        match P.nextEv c'.G t with
        | some w => if ex t (c'.G.trace P.init t) && decide w.IsWrite then c'.add w none none none
          else c'
        | none => c'
    else cs

/-- All interleavings; the terminal configurations are accumulated by signature (the first
configuration of each signature is kept), and the flag records a cut by the depth bound. -/
def runF (bf : Config Q → Ev Q → Ev Q → Bool) (ex : Tid → List (Option Val) → Bool)
    (P : Program Q) : ℕ → Config Q → Std.HashMap String (Config Q) × Bool →
      Std.HashMap String (Config Q) × Bool
  | 0, _, (m, _) => (m, true)
  | n + 1, c, acc =>
    let succs := P.threads.flatMap (movesF bf ex P c)
    if succs.isEmpty then
      let g := MixOracle.sigOf c
      (if acc.1.contains g then acc.1 else acc.1.insert g c, acc.2)
    else succs.foldl (fun acc c' => runF bf ex P n c' acc) acc

/-- Terminal configurations with distinct signatures, and whether a run was cut. -/
def terminals (bf : Config Q → Ev Q → Ev Q → Bool) (P : XProg Q) : List (Config Q) × Bool :=
  let (m, cut) := runF bf P.ex P.toProgram 60 Config.init ({}, false)
  (m.values, cut)

/-! ### The declarative readings -/

/-- `w` before `w'` in a list. -/
def beforeL (l : List (Ev Q)) (w w' : Ev Q) : Bool :=
  match l.idxOf? w, l.idxOf? w' with
  | some i, some j => decide (i < j)
  | _, _ => false

/-- Coherence between two writes. -/
def coB (c : Config Q) (a b : Ev Q) : Bool :=
  (MixOracle.wLocsC c).any fun x => beforeL (c.G.co x) a b

/-- From-read: `r` reads `x` from a write `co`-before `w` (or from the initial value). -/
def frB (c : Config Q) (r w : Ev Q) : Bool :=
  (MixOracle.wLocsC c).any fun x =>
    decide (r.IsReadOf x) && (c.G.co x).contains w &&
      match c.G.mrf r with
      | some .init => true
      | some (.w w₀) => beforeL (c.G.co x) w₀ w
      | none => false

/-- One step of `hb`. -/
def stepHb (c : Config Q) (a b : Ev Q) : Bool :=
  decide (c.G.po a b) || decide (c.G.rfRel a b) || decide (c.G.mrfRel a b) || coB c a b || frB c a b

/-- `hb` (transitive closure over the events). -/
def relHb (c : Config Q) (a b : Ev Q) : Bool :=
  Condpor.Targets.reachNF (stepHb c) c.order c.order.length a b

/-- The mailbox sends. -/
def mboxSends (c : Config Q) : List (Ev Q) := c.order.filter fun s => decide (s.SendOf .mbox)

/-- The receive that read `s`. -/
def readerOf (c : Config Q) (s : Ev Q) : Option (Ev Q) :=
  c.order.find? fun q => decide (c.G.rf q = some (.snd s))

/-- (b), (c) for the order `L` (a list) on the mailbox sends: a mailbox receive `r` that read `s`
has no `L`-earlier mailbox send `s'` to the same destination whose value it accepts, unless `s'`
was read by an earlier receive of the thread of `r`. -/
def bcL (c : Config Q) (L : List (Ev Q)) : Bool :=
  c.order.all fun r =>
    match c.G.rf r with
    | some (.snd s) =>
      !decide (s.SendOf .mbox) || L.all fun s' =>
        decide (s' = s) || !decide (s'.dst? = s.dst?) || !decide (s'.ValMatches r) ||
          !beforeL L s' s ||
          match readerOf c s' with
          | some q => decide (q.tid = r.tid ∧ q.idx < r.idx)
          | none => false
    | _ => true

/-- `L` contains `hb` between mailbox sends. -/
def containsHb (c : Config Q) (L : List (Ev Q)) : Bool :=
  L.all fun a => L.all fun b => !relHb c a b || beforeL L a b

/-- Some order of the mailbox sends contains `hb` and satisfies (b), (c). -/
def mboxOK (c : Config Q) : Bool :=
  (mboxSends c).permutations.any fun L => containsHb c L && bcL c L

/-- Sorted signatures. -/
def sigs (l : List (Config Q)) : List String := (l.map MixOracle.sigOf).mergeSort (· ≤ ·)

/-! ### Witnesses -/

/-- MW1, two senders ordered by from-read: `recv; recv ‖ x := 1; send(0,1) ‖ send(0,2); r := x`.
If `r = 0`, `send(0,2)` happens before `send(0,1)` (hand-derived: 3). -/
def MW1X := ExclWitness.prog3 [[recvM .mbox true, recvM .mbox true],
  [.wr 0 1, sendM .mbox 0 1], [sendM .mbox 0 2, .rd 0]]

/-- MW2, one order for all mailboxes: `recv; recv ‖ send(0,1); send(2,3) ‖ send(2,4); send(0,2);
recv; recv`. Receiving `2` before `1` in thread `0` and `3` before `4` in thread `2` gives the
cycle `1 < 3 < 4 < 2 < 1` (hand-derived: 3; 4 with one order per destination). -/
def MW2X := ExclWitness.prog3 [[recvM .mbox true, recvM .mbox true],
  [sendM .mbox 0 1, sendM .mbox 2 3],
  [sendM .mbox 2 4, sendM .mbox 0 2, recvM .mbox true, recvM .mbox true]]

/-- MW3, a selective receive and a causal order: `send(0,1); recv{1}; recv; recv ‖ send(0,2);
send(2,9) ‖ recv; send(0,1)`. The graph in which `recv{1}` reads thread `2`'s send, the next
receive reads thread `0`'s own send and the last one `send(0,2)` satisfies the causally ordered
conditions but needs `s₁ < s₀ < s₂ < s₁` (hand-derived: 2; 3 with causally ordered
delivery). -/
def MW3X := ExclWitness.prog3 [[sendM .mbox 0 1, recvM .mbox true (.fin {1}), recvM .mbox true,
    recvM .mbox true],
  [sendM .mbox 0 2, sendM .mbox 2 9], [recvM .mbox true, sendM .mbox 0 1]]

/-- MW4, mailbox, `p2p` and `cd` messages to one receiver: `recv_mbox; recv_mbox; recv_p2p;
recv_p2p; recv_cd; recv_cd ‖ send_mbox(0,1); send_p2p(0,3); send_cd(0,5) ‖ send_mbox(0,2);
send_p2p(0,4); send_cd(0,6)` (hand-derived: 8). The three pairs of sends are unrelated by `hb`,
so each pair has two receive orders; the models still share global causality and memory, which
order sends of different models in other programs. -/
def MW4X := ExclWitness.prog3
  [[recvM .mbox true, recvM .mbox true, recvM .p2p true, recvM .p2p true, recvM .cd true,
    recvM .cd true],
   [sendM .mbox 0 1, sendM .p2p 0 3, sendM .cd 0 5], [sendM .mbox 0 2, sendM .p2p 0 4, sendM .cd 0 6]]

/-- MW5, five actions separating `hb` from `porf` and the mailbox from per-sender FIFO:
`recv ‖ x := 1; send(0,1) ‖ send(0,2); r := x`. If `r = 0`, `send(0,2)` happens before `send(0,1)`
and the receive takes `send(0,2)` (hand-derived: 3; 4 with `porf` or without the mailbox
condition). -/
def MW5X := ExclWitness.prog3 [[recvM .mbox true], [.wr 0 1, sendM .mbox 0 1],
  [sendM .mbox 0 2, .rd 0]]

/-- The witnesses with the hand-derived counts, and whether they have exclusive accesses. -/
def mboxW : List (String × XProg VPred × Nat × Bool) :=
  [("PW1", PW1X .mbox, 1, false), ("PW2", PW2X .mbox, 2, false), ("PW3", PW3X .mbox, 1, false),
   ("PW4", PW4X .mbox, 1, false), ("PW5", PW5X .mbox, 3, false), ("PW7", PW7X .mbox, 2, false),
   ("PW8", PW8X .mbox, 3, false), ("PW9", PW9X .mbox, 1, false), ("PW10", PW10X .mbox, 2, false),
   ("PW11", PW11X .mbox, 3, false), ("PW12", PW12X .mbox, 1, false), ("PW13", PW13X .mbox, 3, false),
   ("LW1", LW1X .mbox, 4, true), ("LW2", LW2X .mbox, 5, true), ("MW1", MW1X, 3, false),
   ("MW2", MW2X, 3, false), ("MW3", MW3X, 2, false), ("MW4", MW4X, 8, false),
   ("OW1", OW1X, 2, false), ("MW5", MW5X, 3, false)]

/-- The selections. -/
def selsM : List (String × Sel VPred) := [("least", .least), ("greatest", .greatest), ("ctx", .ctx)]

/-- One row for a witness: the operational set, the declarative set, and the explorer runs (not
exhausted, signatures pairwise distinct, set equal to the operational set); `which` selects the
explorer runs (`all`, `least`, `none`). -/
def rowM (which : String) (n : String) (P : XProg VPred) (h : Nat) (ex : Bool) : String :=
  let (opT, cut1) := terminals timeRule P
  let (uT, cut2) := terminals MixOracle.before P
  let op := sigs opT
  let dec := sigs (uT.filter mboxOK)
  let sl := if which == "all" then selsM else if which == "least" then selsM.take 1 else []
  let runs : List (String × ResultX VPred) :=
    (sl.map fun (s, T) => (s!"excl-{s}", exploreAllEC T P 100000)) ++
    (if ex then [] else sl.map fun (s, T) => (s!"plain-{s}", exploreAllC T P.toProgram 100000))
  let bad := runs.filter fun (_, R) =>
    R.exhausted || sigs R.reported != op ||
      (R.reported.map MixOracle.sigOf).eraseDups.length != R.reported.length
  let ok := !cut1 && !cut2 && op == dec && op.length == h && bad.isEmpty
  s!"{n}: operational {op.length} declarative {dec.length} sets-equal {op == dec} explorer-runs {runs.length} explorer-bad {bad.map (·.1)} visits {runs.map (·.2.visited)} cut {cut1 || cut2} hand {h} {if ok then "EQUAL" else "DIFFERENT"}"

end Mixed.Pf.MboxOracle
