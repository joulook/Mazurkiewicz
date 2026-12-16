import Mazurkiewicz.Mixed.Proof.M0Corr

/-!
# Mixed: checked counterparts of the theorems on the search, on the reference explorer

These are **checks** (`#guard`, evaluation, no `native_decide`), not proofs. They run the reference
explorer's executable explorer (`Mixed/Explore.lean`, variant `.ref`, ties `.least`, `.greatest`,
`.ctx`) on the programs of `M0Corr.progsW` (K1–K12, W1–W5) under **every** thread order, and test
the executable counterparts of the proved statements:

* `optimalityX` / `ReachX.eq_of_abs_eq` (no graph is reached twice): the reference explorer's `dfs`
  counts `repeated = 0` on every run, the run is not cut by fuel, and the reported signatures are
  pairwise distinct;
* `StepX.branch_inj` (one successor per branch): on every configuration the reference explorer
  reaches, the successor list of `succs` has pairwise distinct signatures;
* `reported_mem_semX` (soundness): every configuration the reference explorer reaches without next
  event translates (`toPf`) to a well-formed, consistent proof-level graph, decided by the proved
  deciders `wfPfB_iff`, `consPfB_iff`.

Also checked: no dead end, and on every run the reported signature set equals the operational
oracle's (`oracleSigs`). The counts are pinned exactly.

What is **not** proved: the successor correspondence (the reference explorer's `succs` enumerates
exactly the `StepX` successors of the translated configuration, with agreeing ties), hence nothing
here transfers `exploreX_spec` to the reference explorer's `dfs`. These guards are evidence, not
that correspondence.
-/

namespace Mixed.Corr

open Mixed

/-- No duplicates in a list of signatures. -/
def nodupSig (l : List Sig) : Bool :=
  l.length == (l.foldl (fun acc s => if acc.contains s then acc else s :: acc) []).length

/-- All runs with the tie `k`: every program of `progsW` under every thread order. -/
def runs (k : TieK) : List (Prog × List Tid × St) :=
  progsW.flatMap fun P => (perms (List.range P.codes.size)).map fun o =>
    (P, o, explore .ref k P o 100000)

/-- Oracle signatures of each program of `progsW` (fuel 100000), with exhaustion. -/
def oracles : List (Prog × Oracle.Res) := progsW.map fun P => (P, oracleSigs 100000 P)

/-- Number of runs, runs cut by fuel, repeated visits, runs with duplicate reports, reports,
dead ends, oracles cut by fuel, runs whose reported signature set differs from the oracle's. -/
def optStats (k : TieK) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let rs := runs k
  let os := oracles
  (rs.length, (rs.filter (·.2.2.exhausted)).length,
    rs.foldl (fun n r => n + r.2.2.repeated) 0,
    (rs.filter fun r => !nodupSig r.2.2.reports.toList).length,
    rs.foldl (fun n r => n + r.2.2.reports.size) 0,
    rs.foldl (fun n r => n + r.2.2.dead) 0,
    (os.filter (·.2.exhausted)).length,
    (rs.filter fun (P, _, st) => match os.find? (fun o => o.1.codes == P.codes) with
      | some (_, o) => !(st.reports.all (o.sigs.contains ·) &&
          o.sigs.toList.all (st.reports.contains ·))
      | none => true).length)

#eval (optStats .least, optStats .greatest, optStats .ctx)

-- pinned: 73 runs, none cut, no repeated visit, no duplicate report, 398 reports, no
-- dead end, no oracle cut, reported signature set equal to the oracle's on every run; each tie
#guard optStats .least == (73, 0, 0, 0, 398, 0, 0, 0)
#guard optStats .greatest == (73, 0, 0, 0, 398, 0, 0, 0)
#guard optStats .ctx == (73, 0, 0, 0, 398, 0, 0, 0)

/-- `reachO` (`M0Corr`) with the tie `k`. -/
def reachK (k : TieK) (P : Prog) (o : List Tid) : Nat → List Graph → List Graph → List Graph
  | 0, _, acc => acc
  | n + 1, front, acc =>
    let next := front.flatMap fun g => match succs .ref k P o g with
      | some (gs, _) => gs
      | none => []
    reachK k P o n next (acc ++ next)

/-- All configurations reached (in at most 12 steps) under every order with the tie `k`. -/
def reachedAll (k : TieK) : List (Prog × List Tid × Graph) :=
  progsW.flatMap fun P => (perms (List.range P.codes.size)).flatMap fun o =>
    (reachK k P o 12 [{}] [{}]).map fun g => (P, o, g)

/-- Configurations whose successor list (tie `k`) has two successors with the same signature. -/
def branchDup (k : TieK) : Nat :=
  (reachedAll k).filter (fun (P, o, g) => match succs .ref k P o g with
    | some (l, _) => !nodupSig (l.map Graph.sig)
    | none => false) |>.length

/-- Final configurations (no next event), and those not well-formed or not consistent after
translation. -/
def finalStats (k : TieK) : Nat × Nat :=
  let fs := (reachedAll k).filter fun (P, o, g) => (nextX P o g).isNone
  (fs.length, (fs.filter fun (_, _, g) => !(wfPfB g && consPfB g)).length)

#eval [TieK.least, .greatest, .ctx].map fun k => ((reachedAll k).length, branchDup k, finalStats k)

-- pinned: 931 configurations within 12 steps, no duplicate successor signature, 398 finals,
-- all translating to well-formed consistent graphs (proved deciders); each tie
#guard [TieK.least, .greatest, .ctx].all fun k =>
  ((reachedAll k).length, branchDup k, finalStats k) == (931, 0, 398, 0)

end Mixed.Corr
