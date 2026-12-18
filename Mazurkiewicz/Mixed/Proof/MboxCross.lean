import Mazurkiewicz.Mixed.Proof.MixCross
import Mazurkiewicz.Mixed.Proof.MboxOracle

/-!
# Mailbox messages: the explorers against the operational oracle on generated programs (evidence,
not proof)

As `MixCross.lean`, with four models (`asyn`, `p2p`, `cd`, `mbox`) assigned to the message
positions: for each program `P` of the generator of `Base.lean` and each assignment `κ`, the
program `progPfK P κ` is run by `exploreAllC` and `exploreAllEC` (no exclusive access), each with
the selections `least`, `greatest`, `ctx`, and by the operational oracle of `MboxOracle.lean`
(one queue per receiver in execution order). A run agrees if it is not exhausted, its reported
graphs have pairwise distinct signatures, and the set of signatures equals the oracle's.

Variants that must fail: `noMbox` runs the explorers of `Model.mix` (no mailbox condition);
`porfO` replaces the oracle by the terminal graphs with unordered mailbox delivery that have an
order of the mailbox sends containing `porf` (instead of `hb`) with (b), (c).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Corr

open Mixed.Pf (Ev Lab Comm)

/-- All assignments of one of four models to `n` positions. -/
def kindsN4 : Nat → List (List Comm)
  | 0 => [[]]
  | n + 1 => (kindsN4 n).flatMap fun l => [.asyn :: l, .p2p :: l, .cd :: l, .mbox :: l]

variable {Q : Type} [DecidableEq Q] [Membership Pf.Val Q] [∀ (v : Pf.Val) (q : Q), Decidable (v ∈ q)]

/-- `cmpRun` for any predicate type. -/
def cmpRunQ (name : String) (R : Pf.ResultX Q) (orc : List String) (m : MixMis) : MixMis :=
  let sigs := R.reported.map Pf.MixOracle.sigOf
  let m := { m with
    runs := m.runs + 1
    reports := m.reports + sigs.length
    exhausted := m.exhausted + (if R.exhausted then 1 else 0)
    dup := m.dup + (if sigs.eraseDups.length == sigs.length then 0 else 1)
    diff := m.diff + (if sortS sigs == orc then 0 else 1) }
  if m.bad > 0 && m.first.isNone then
    { m with first := some s!"{name}: explorer {sortS sigs} oracle {orc}" }
  else m

/-- Some order of the mailbox sends contains `porf` and satisfies (b), (c). -/
def porfOK (c : Pf.Config Q) : Bool :=
  (Pf.MboxOracle.mboxSends c).permutations.any fun L =>
    (L.all fun a => L.all fun b => !c.porfB a b || Pf.MboxOracle.beforeL L a b) &&
      Pf.MboxOracle.bcL c L

/-- The oracle's signatures, and whether a run was cut. -/
def oracleSigs (V : String) (P : Pf.XProg Q) : List String × Bool :=
  if V == "porfO" then
    let (u, cut) := Pf.MboxOracle.terminals Pf.MixOracle.before P
    (sortS (Pf.MboxOracle.sigs (u.filter porfOK)), cut)
  else
    let (o, cut) := Pf.MboxOracle.terminals Pf.MboxOracle.timeRule P
    (sortS (Pf.MboxOracle.sigs o), cut)

/-- One program with exclusive accesses (`plain`: also the explorer without exclusive accesses). -/
def mboxProgX (V : String) (fuel : Nat) (name : String) (PX : Pf.XProg Q) (plain : Bool)
    (m : MixMis) : MixMis := Id.run do
  let (orc, cut) := oracleSigs V PX
  let mut m := { m with
    variants := m.variants + 1
    oracleGraphs := m.oracleGraphs + orc.length
    oracleCut := m.oracleCut + (if cut then 1 else 0) }
  for (s, T) in ([("least", .least), ("greatest", .greatest), ("ctx", .ctx)] : List (String × Pf.Sel Q)) do
    if plain then
      let R := if V == "noMbox" then Pf.exploreMixC T PX.toProgram fuel
        else Pf.exploreAllC T PX.toProgram fuel
      m := cmpRunQ s!"{name} plain {s}" R orc m
    let RE := if V == "noMbox" then Pf.exploreMixEC T PX fuel else Pf.exploreAllEC T PX fuel
    m := cmpRunQ s!"{name} excl {s}" RE orc m
  return m

/-- One generated program under every assignment of four models. -/
def mboxProg (V : String) (fuel : Nat) (P : Prog) (m : MixMis) : MixMis := Id.run do
  let pos := msgPos P
  let mut m := { m with programs := m.programs + 1 }
  for ks in kindsN4 pos.length do
    m := mboxProgX V fuel s!"{P.str} kinds {pos.zip (ks.map commS)}"
      (xOf (progPfK P (kappa pos ks))) true m
  return m

/-- The witnesses of `MboxOracle.lean` (those named in `names`, or all if it is empty). -/
def mboxWitnesses (V : String) (names : List String) : MixMis :=
  Pf.MboxOracle.mboxW.foldl (fun m (n, P, _, ex) =>
    if names.isEmpty || names.contains n then mboxProgX V 100000 n P (!ex) m else m) {}

/-- The variants. -/
def mboxVariants : List String := ["ok", "noMbox", "porfO"]

/-- Slice `k` of `m` of the programs of bound `(T, L, N, cap)`; at most `maxP` programs if
`maxP > 0`. -/
def mboxSlice (V : String) (T L N cap k m maxP : Nat) : IO MixMis := do
  let acc ← IO.mkRef ({} : MixMis)
  let idx ← IO.mkRef 0
  let t0 ← IO.monoMsNow
  let _ ← forGen T L N cap fun P => do
    let n ← idx.modifyGet fun n => (n, n + 1)
    if n % m != k then return true
    acc.modify (mboxProg V 100000 P)
    let a ← acc.get
    if a.programs % 500 == 0 then
      IO.eprintln s!"  {a.programs} programs (index {n}), {a.variants} variants, {a.runs} runs, bad {a.bad}, {((← IO.monoMsNow) - t0) / 1000} s"
    return maxP == 0 || a.programs < maxP
  let a ← acc.get
  IO.println s!"variant {V} bound ({T},{L},{N},{cap}) four models slice {k}/{m}: indices {← idx.get}"
  IO.println s!"{repr a}"
  IO.println s!"signature differences {a.diff}, exhausted {a.exhausted}, duplicates {a.dup}, oracle cuts {a.oracleCut}"
  IO.println s!"RESULT: {if a.programs == 0 then "EMPTY COVERAGE" else if a.bad == 0 then "no difference" else "DIFFERENCE"}; time {((← IO.monoMsNow) - t0) / 1000} s"
  return a

end Mixed.Corr
