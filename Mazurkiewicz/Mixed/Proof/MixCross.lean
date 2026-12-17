import Mazurkiewicz.Mixed.Proof.MixOracle
import Mazurkiewicz.Mixed.Proof.MixDefs
import Mazurkiewicz.Mixed.Proof.M0Prog

/-!
# Mixed with ordered messages per model: the executable explorers against the oracle on generated
programs (evidence, not proof)

For each program `P` of the generator of `Base.lean` (`forGen T L N cap`: up to `T` threads, code
trees of depth at most `L`, at most `N` nodes in all and `cap` per thread, location `0`, values
`0, 1`, asynchronous sends and receives), and each assignment `κ` of a model (`asyn`, `p2p`, `cd`)
to every message position of `P` (a thread and an index at which some branch of the thread's tree
has a send or a receive), the program `progPfK P κ` (the labels of `progPf P` with the model of
their position) is run by

* the plain explorer `exploreMixC` and the explorer with exclusive accesses `exploreMixEC` (no
  exclusive access), each with the selections `least`, `greatest`, `ctx`;
* the oracle of `Pf.MixOracle.lean` (every interleaving, per-model delivery rule).

A run agrees if it is not exhausted, its reported graphs have pairwise distinct signatures
(`Pf.MixOracle.sigOf`), and the set of these signatures equals the oracle's set.

Variants that must fail (to show that the comparison can fail): `brokenX` replaces the explorer by
the explorer of the program-order model (`exploreP2PC`, no `cd` condition); `brokenO` runs the
oracle on the program with every message relabelled `asyn` (no order at all).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Corr

open Mixed.Pf (Ev Lab Comm)

/-- The label `l` with the model `m` if it is a send or a receive. -/
def kindL (m : Comm) : Lab Pred → Lab Pred
  | .msg (.send _ d v) => .msg (.send m d v)
  | .msg (.recv a p) => .msg (.recv ⟨m, a.blocking⟩ p)
  | l => l

theorem kindL_stops {m : Comm} {l₀ l : Must.Lab Pred} (h : kindL m (.msg l₀) = .msg l)
    (hs : Must.Lab.Stops l) : Must.Lab.Stops l₀ := by
  cases l₀ <;> simp [kindL] at h <;> subst h <;> simpa [Must.Lab.Stops] using hs

/-- The reference program `P` with the model `κ t i` at index `i` of thread `t`. -/
def progPfK (P : Prog) (κ : Tid → Nat → Comm) : Pf.Program Pred where
  threads := (progPf P).threads
  nodup := (progPf P).nodup
  step t u := ((progPf P).step t u).map (kindL (κ t u.length))
  init := fun _ => 0
  step_none t ht := by simp [(progPf P).step_none t ht]
  stop t u l h hs := by
    obtain ⟨l₀, h₀, hl⟩ := Option.map_eq_some_iff.mp h
    rcases l₀ with l₀ | a
    · show Option.map (kindL (κ t (u ++ [none]).length)) ((progPf P).step t (u ++ [none])) = none
      rw [(progPf P).stop t u l₀ h₀ (kindL_stops hl hs)]
      rfl
    · simp [kindL] at hl
  nd_ne t u S h := by
    obtain ⟨l₀, h₀, hl⟩ := Option.map_eq_some_iff.mp h
    rcases l₀ with l₀ | a
    · cases l₀ <;> simp [kindL] at hl
      subst hl
      exact (progPf P).nd_ne t u _ h₀
    · simp [kindL] at hl

/-- The program without exclusive accesses. -/
def xOf (P : Pf.Program Pred) : Pf.XProg Pred where
  toProgram := P
  ex := fun _ _ => false
  ex_rw := fun _ _ h => by cases h
  ex_write := fun _ _ _ _ h => by cases h

/-- The indices of a code tree at which some branch has a send or a receive. -/
def msgIdx : Code → Nat → List Nat
  | .done, _ | .block, _ | .error, _ => []
  | .store _ k, i => msgIdx k (i + 1)
  | .send _ _ k, i => i :: msgIdx k (i + 1)
  | .load k0 k1, i => msgIdx k0 (i + 1) ++ msgIdx k1 (i + 1)
  | .recvB _ k0 k1, i => i :: (msgIdx k0 (i + 1) ++ msgIdx k1 (i + 1))
  | .recvNB _ kb k0 k1, i => i :: (msgIdx kb (i + 1) ++ msgIdx k0 (i + 1) ++ msgIdx k1 (i + 1))
  | .choose k0 k1, i => msgIdx k0 (i + 1) ++ msgIdx k1 (i + 1)

/-- The message positions of a program. -/
def msgPos (P : Prog) : List (Tid × Nat) :=
  ((List.range P.codes.size).flatMap fun t =>
    (msgIdx (P.codes.getD t .done) 0).map fun i => (t, i)).eraseDups

/-- All assignments of a model to `n` positions. -/
def kindsN : Nat → List (List Comm)
  | 0 => [[]]
  | n + 1 => (kindsN n).flatMap fun l => [.asyn :: l, .p2p :: l, .cd :: l]

/-- The assignment of a list of models to the positions. -/
def kappa (pos : List (Tid × Nat)) (ks : List Comm) (t : Tid) (i : Nat) : Comm :=
  ((pos.zip ks).find? (fun x => x.1 == (t, i))).map (·.2) |>.getD .asyn

def commS : Comm → String
  | .asyn => "a" | .p2p => "p" | .cd => "c" | .mbox => "m"

/-- The destinations of the sends of a code tree. -/
def sendDsts : Code → List Tid
  | .done | .block | .error => []
  | .store _ k => sendDsts k
  | .send t _ k => t :: sendDsts k
  | .load k0 k1 | .recvB _ k0 k1 | .choose k0 k1 => sendDsts k0 ++ sendDsts k1
  | .recvNB _ kb k0 k1 => sendDsts kb ++ sendDsts k0 ++ sendDsts k1

/-- The tree has a receive. -/
def hasRecv : Code → Bool
  | .done | .block | .error => false
  | .store _ k | .send _ _ k => hasRecv k
  | .load k0 k1 | .choose k0 k1 => hasRecv k0 || hasRecv k1
  | .recvB _ _ _ | .recvNB _ _ _ _ => true

/-- The tree has a memory access. -/
def hasMem : Code → Bool
  | .done | .block | .error => false
  | .store _ _ | .load _ _ => true
  | .send _ _ k => hasMem k
  | .recvB _ k0 k1 | .choose k0 k1 => hasMem k0 || hasMem k1
  | .recvNB _ kb k0 k1 => hasMem kb || hasMem k0 || hasMem k1

/-- The shape in which a causal order of two sends from different threads can matter: two
threads have a send to one thread `d` that has a receive, and a thread other than `d` has a memory
access or a receive (a possible causal link between the senders). -/
def cdShape (P : Prog) : Bool :=
  let n := P.codes.size
  let code (t : Nat) := P.codes.getD t .done
  (List.range n).any fun d => hasRecv (code d) &&
    ((List.range n).filter fun t => (sendDsts (code t)).contains d).length ≥ 2 &&
    (List.range n).any fun t => t != d && (hasMem (code t) || hasRecv (code t))

/-- The assignments of a comparison: all (`all`) or one model for every position (`uniform`). -/
def assignments (A : String) (n : Nat) : List (List Comm) :=
  if A == "uniform" then [.asyn, .p2p, .cd].map fun k => List.replicate n k else kindsN n

/-- Counters of the comparison. -/
structure MixMis where
  programs : Nat := 0
  variants : Nat := 0
  runs : Nat := 0
  reports : Nat := 0
  oracleGraphs : Nat := 0
  exhausted : Nat := 0
  dup : Nat := 0
  diff : Nat := 0
  oracleCut : Nat := 0
  first : Option String := none
  deriving Repr, Inhabited

def MixMis.bad (m : MixMis) : Nat := m.exhausted + m.dup + m.diff + m.oracleCut

/-- Sorted, duplicate-free signatures. -/
def sortS (l : List String) : List String := l.eraseDups.mergeSort (· ≤ ·)

/-- Compare one explorer run with the oracle's signatures. -/
def cmpRun (name : String) (R : Pf.ResultX Pred) (orc : List String) (m : MixMis) : MixMis :=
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

/-- One program under every assignment of models; `V` is `ok`, `brokenX` or `brokenO`. -/
def mixProg (V : String) (fuel : Nat) (P : Prog) (m : MixMis) (A : String := "all") : MixMis := Id.run do
  let pos := msgPos P
  let mut m := { m with programs := m.programs + 1 }
  for ks in assignments A pos.length do
    let PK := progPfK P (kappa pos ks)
    let PO := if V == "brokenO" then progPfK P (fun _ _ => .asyn) else PK
    let raw := Pf.MixOracle.run (fun _ _ => false) PO 40 Pf.Config.init []
    let orc := sortS (raw.filter (· != "EXHAUSTED"))
    m := { m with
      variants := m.variants + 1
      oracleGraphs := m.oracleGraphs + orc.length
      oracleCut := m.oracleCut + (if raw.contains "EXHAUSTED" then 1 else 0) }
    let name := s!"{P.str} kinds {pos.zip (ks.map commS)}"
    for (s, T) in [("least", Pf.Sel.least), ("greatest", .greatest), ("ctx", .ctx)] do
      let R := if V == "brokenX" then Pf.exploreP2PC T PK fuel else Pf.exploreMixC T PK fuel
      m := cmpRun s!"{name} plain {s}" R orc m
      m := cmpRun s!"{name} excl {s}" (Pf.exploreMixEC T (xOf PK) fuel) orc m
  return m

/-- Slice `k` of `m` of the programs of bound `(T, L, N, cap)` (by generation index); stops at
`maxP` programs of the slice if `maxP > 0`. -/
def mixSlice (V : String) (T L N cap k m maxP : Nat) (A : String := "all") (shape := false) :
    IO MixMis := do
  let acc ← IO.mkRef ({} : MixMis)
  let idx ← IO.mkRef 0
  let t0 ← IO.monoMsNow
  let _ ← forGen T L N cap fun P => do
    if shape && !cdShape P then return true
    let n ← idx.modifyGet fun n => (n, n + 1)
    if n % m != k then return true
    acc.modify (fun x => mixProg V 100000 P x A)
    let a ← acc.get
    if a.programs % 500 == 0 then
      IO.eprintln s!"  {a.programs} programs (index {n}), {a.variants} variants, {a.runs} runs, bad {a.bad}, {((← IO.monoMsNow) - t0) / 1000} s"
    return maxP == 0 || a.programs < maxP
  let a ← acc.get
  IO.println s!"variant {V} bound ({T},{L},{N},{cap}) assignments {A} shape {shape} slice {k}/{m}: indices {← idx.get}"
  IO.println s!"{repr a}"
  IO.println s!"RESULT: {if a.bad == 0 then "no difference" else "DIFFERENCE"}; time {((← IO.monoMsNow) - t0) / 1000} s"
  return a

/-- A program with known counts: `recv; recv ‖ send(0,0); send(0,1)` (hand-derived: 2 graphs
if both sends are `asyn`, 1 if both are `p2p` or both `cd`). -/
def knownP : Prog :=
  { codes := #[.recvB .any (.recvB .any .done .done) (.recvB .any .done .done),
      .send 0 0 (.send 0 1 .done)] }

/-- The number of reports of the plain explorer and of the oracle on `knownP` with one model for
every position. -/
def knownCounts (k : Comm) : Nat × Nat :=
  let PK := progPfK knownP (fun _ _ => k)
  ((Pf.exploreMixC .least PK 1000).reported.length,
    (sortS ((Pf.MixOracle.run (fun _ _ => false) PK 40 Pf.Config.init []).filter (· != "EXHAUSTED"))).length)

/-- A program in which a `cd` order is visible: `recv ‖ send(0,0); x := 1 ‖ r := x; send(0,1)`.
If `r = 1`, the first send is causally before the second, and a `cd` receive must take the first
one; the program-order model also lets it take the second. -/
def knownCD : Prog :=
  { codes := #[.recvB .any .done .done, .send 0 0 (.store 1 .done),
      .load (.send 0 1 .done) (.send 0 1 .done)] }

end Mixed.Corr
