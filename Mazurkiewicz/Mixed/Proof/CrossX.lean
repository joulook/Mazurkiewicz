import Mazurkiewicz.Mixed.Proof.RunX
import Mazurkiewicz.Mixed.Proof.M0Corr

/-!
# Mixed: the reference explorer against the verified executable explorer (evidence, not proof)

Must's `CrossCheck.agree` shape. For a reference program `P`, a thread order `o` and a tie `k`, it
runs the reference explorer's `explore .ref k P o` and the verified `exploreXC (selOf k) (progPfO P
o)` and requires:

* neither run exhausted its fuel; equal numbers of visits and of dead ends; the reference explorer
  has no repeated visit;
* the reported graphs equal, in report order and as multisets of signatures;
* at **every** configuration the verified explorer visits, translated to a reference graph (`toM0`:
  events in insertion order, sources by identity, `co` of location 0), the reference explorer's
  `succs` and the verified `succC` give the same successors: `none` together, and otherwise the same
  list of (signature, insertion order) pairs (in order), hence the same multiset of signatures.

This is a **check** (`#guard`, evaluation), not a theorem: it does not prove that the two explorers
agree on every program.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Corr

open Mixed.Pf (Ev Lab)

/-- The reference action of a translated label (inverse of `lab`). -/
def actOf : Lab Pred → Act
  | .mem (.read _) => .load
  | .mem (.write _ v) => .store v
  | .msg (.send _ t v) => .send t v
  | .msg (.recv a p) => if a.blocking then .recvB p else .recvNB p
  | .msg (.nd _) => .choose
  | .msg .block => .block
  | .msg .error => .error

theorem actOf_lab (a : Act) : actOf (lab a) = a := by cases a <;> rfl

/-- The identity of a proof-level event. -/
def idOf (e : Ev Pred) : EvId := (e.tid, e.idx)

def msrcM : Pf.MSrc Pred → MSrc
  | .init => .init
  | .w w => .w (idOf w)

def srcM : Pf.Src Pred → Src
  | .bot => .bot
  | .snd s => .snd (idOf s)

/-- A proof-level event as a reference event. -/
def xeOf (G : Pf.Graph Pred) (e : Ev Pred) : XE :=
  { tid := e.tid, idx := e.idx, act := actOf e.lab, mrf := (G.mrf e).map msrcM,
    rf := (G.rf e).map srcM, nd := G.nd e }

/-- A proof-level configuration as a reference graph (array in insertion order). -/
def toM0 (c : Pf.Config Pred) : Graph :=
  { evs := (c.order.map (xeOf c.G)).toArray, co := (c.G.co 0).map idOf }

/-- Multiset equality of two lists (by counts). -/
def msEq {α : Type} [BEq α] (a b : List α) : Bool :=
  a.length == b.length && a.all (fun x => a.count x == b.count x)

/-- Mismatch counters of one comparison. -/
structure Mis where
  runs : Nat := 0
  exhausted : Nat := 0
  visits : Nat := 0
  dead : Nat := 0
  repeated : Nat := 0
  reportsList : Nat := 0
  reportsMs : Nat := 0
  succNone : Nat := 0
  succList : Nat := 0
  succMs : Nat := 0
  configs : Nat := 0
  /-- reports of the verified explorer -/
  reportsA : Nat := 0
  first : Option String := none
  deriving Repr, Inhabited

def Mis.bad (m : Mis) : Nat :=
  m.exhausted + m.visits + m.dead + m.repeated + m.reportsList + m.reportsMs + m.succNone +
    m.succList + m.succMs

/-- The (signature, order) of a reference graph. -/
def key (g : Graph) : Sig × List EvId := (g.sig, g.order)

/-- Compare the reference explorer against the verified explorer on one program, order and tie. -/
def crossOne (P : Prog) (o : List Tid) (k : TieK) (fuel : Nat) (m : Mis) : Mis := Id.run do
  let s := explore .ref k P o fuel
  let R := Pf.exploreXC (selOf k) (progPfO P o) fuel
  let PP := progPfO P o
  let repA := R.reported.map fun c => (toM0 c).sig
  let mut m := { m with
    runs := m.runs + 1
    reportsA := m.reportsA + R.reported.length
    exhausted := m.exhausted + (if s.exhausted || R.exhausted then 1 else 0)
    visits := m.visits + (if s.visited == R.visited then 0 else 1)
    dead := m.dead + (if s.dead == R.dead then 0 else 1)
    repeated := m.repeated + s.repeated
    reportsList := m.reportsList + (if s.reports.toList == repA then 0 else 1)
    reportsMs := m.reportsMs + (if msEq s.reports.toList repA then 0 else 1) }
  for c in R.seen do
    let g := toM0 c
    m := { m with configs := m.configs + 1 }
    match succs .ref k P o g, Pf.succC (selOf k) PP c with
    | none, none => pure ()
    | some (l0, _), some lA =>
      let k0 := l0.map key
      let kA := lA.map (fun c' => key (toM0 c'))
      if k0 != kA then m := { m with succList := m.succList + 1 }
      if !msEq (k0.map Prod.fst) (kA.map Prod.fst) then m := { m with succMs := m.succMs + 1 }
    | _, _ => m := { m with succNone := m.succNone + 1 }
    if m.bad > 0 && m.first.isNone then
      m := { m with first := some s!"{P.str} order {o} tie {k.str} at {g.sig.str}" }
  if m.bad > 0 && m.first.isNone then
    m := { m with first := some s!"{P.str} order {o} tie {k.str} (run level)" }
  return m

/-- Every order and every tie of one program. -/
def crossProg (fuel : Nat) (P : Prog) (m : Mis) : Mis :=
  (perms (List.range P.codes.size)).foldl (fun m o =>
    [TieK.least, .greatest, .ctx].foldl (fun m k => crossOne P o k fuel m) m) m

/-- The witnesses K1–K12, W1–W5. -/
def crossWitnesses : Mis := progsW.foldl (fun m P => crossProg 100000 P m) {}

-- pinned: 73 (program, order) pairs × 3 ties = 219 runs, 2,793 compared configurations,
-- 3 × 398 reports of the verified explorer, no mismatch of any kind
#guard let m := crossWitnesses
  m.runs == 219 && m.configs == 2793 && m.reportsA == 1194 && m.bad == 0

end Mixed.Corr

namespace Mixed.Corr

/-- The smoke bound of `Check.lean` (T ≤ 3, depth ≤ 2, per-thread size ≤ 2, total ≤ 3). -/
def smokeT : Nat := 3
def smokeL : Nat := 2
def smokeN : Nat := 3
def smokeCap : Nat := 2

/-- Bound `(T, L, N, cap)` by name, as in `Mixed.Check.bounds`: smoke = (3,2,3,2),
87,811 programs; accept = (3,2,4,2), 1,873,411 programs. -/
def boundOf : String → Option (Nat × Nat × Nat × Nat)
  | "smoke" => some (smokeT, smokeL, smokeN, smokeCap)
  | "accept" => some (3, 2, 4, 2)
  | _ => none

/-- Slice `k` of `m` of the programs of bound `(T, L, N, cap)` (by generation index), plus the
witnesses K1–K12, W1–W5 in slice 0. -/
def crossSliceB (T L N cap k m : Nat) : IO Mis := do
  let acc ← IO.mkRef ({} : Mis)
  let idx ← IO.mkRef 0
  let progs ← IO.mkRef 0
  let t0 ← IO.monoMsNow
  let _ ← forGen T L N cap fun P => do
    let n ← idx.modifyGet fun n => (n, n + 1)
    if n % m != k then return true
    acc.modify (crossProg 100000 P)
    let p ← progs.modifyGet fun p => (p + 1, p + 1)
    if p % 500 == 0 then
      let a ← acc.get
      let t1 ← IO.monoMsNow
      IO.eprintln s!"  {p} programs (index {n}), {a.runs} runs, bad {a.bad}, {(t1 - t0) / 1000} s"
    return true
  if k == 0 then
    for P in progsW do acc.modify (crossProg 100000 P)
  let a ← acc.get
  IO.println s!"bound ({T},{L},{N},{cap}) slice {k}/{m}: programs {← progs.get} (+ witnesses in slice 0), generated indices {← idx.get}"
  IO.println s!"{repr a}"
  IO.println s!"RESULT: {if a.bad == 0 then "no difference" else "DIFFERENCE"}; time {((← IO.monoMsNow) - t0) / 1000} s"
  return a

/-- The smoke slice (unchanged entry point). -/
def crossSlice (k m : Nat) : IO Mis := crossSliceB smokeT smokeL smokeN smokeCap k m

end Mixed.Corr
