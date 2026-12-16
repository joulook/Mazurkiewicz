import Mazurkiewicz.Mixed.Explore
import Mazurkiewicz.Mixed.Oracle
import Mazurkiewicz.Mixed.Witness
import Std.Data.HashMap

/-!
# Mixed reference explorer: the bounded cross-check (`Check`)

`main [mode, bound, tie, variant, k, m, fuelE, fuelO]`:
* `count smoke|accept`: print the number of programs of the bound;
* `run smoke|accept least|greatest|ctx|all ref|noReader|noMemEdges|badCanon k m fuelE fuelO`:
  for the programs with index `n ≡ k (mod m)`, every thread order and the selected ties, run the
  explorer (`fuelE` visits per run) and compare with the oracle (`fuelO` states, run once per
  program: its result does not depend on the thread order).

Exit 0 iff every search completed, all counters are 0 and every index of the slice was
processed; 1 on a difference, 2 on exhaustion, 3 on a harness error. The first program with a
difference or an exhaustion stops the slice (stop rule); its outputs are printed.
Progress goes to stderr every 1000 programs of the slice.
-/

namespace Mixed.Check

structure Bound where
  name : String
  T : Nat
  L : Nat
  N : Nat
  /-- per-thread size cap -/
  cap : Nat

/-- The bounds: T ≤ 3, depth ≤ 2, per-thread size ≤ 2, total size ≤ 3
(smoke) or ≤ 4 (accept); the witnesses K1-K12 follow the generated programs as explicit entries
(indices after the generated ones). -/
def bounds : List Bound := [⟨"smoke", 3, 2, 3, 2⟩, ⟨"accept", 3, 2, 4, 2⟩]

/-- The explicit witness entries. -/
def witnesses : List Prog := open Witness in [K1, K2, K3, K4, K5, K6, K7, K8, K9, K10, K11, K12]

def parseTie : String → Option (List TieK)
  | "least" => some [.least] | "greatest" => some [.greatest] | "ctx" => some [.ctx]
  | "all" => some [.least, .greatest, .ctx] | _ => none

def parseVariant : String → Option Variant
  | "ref" => some .ref | "noReader" => some .noReader | "noMemEdges" => some .noMemEdges
  | "badCanon" => some .badCanon | _ => none

/-- Counters of a slice. -/
structure Acc where
  programs : Nat := 0
  first : Option Nat := none
  last : Option Nat := none
  orders : Nat := 0
  runs : Nat := 0
  visited : Nat := 0
  maxVisited : Nat := 0
  oracleStates : Nat := 0
  missed : Nat := 0
  extra : Nat := 0
  mult : Nat := 0
  repeated : Nat := 0
  dead : Nat := 0
  exhE : Nat := 0
  exhO : Nat := 0
  /-- the first failure: kind, index, program, order, tie, signature, details -/
  fail : Option String := none
  diff : Bool := false

def sigsStr (l : List Sig) : String := String.intercalate "\n    " (l.map Sig.str)

/-- Check one program (index `n`) under every order and the ties `ks`. -/
def checkProg (V : Variant) (ks : List TieK) (fuelE fuelO n : Nat) (P : Prog) (a : Acc) : Acc :=
  Id.run do
  let o := oracleSigs fuelO P
  let mut a := { a with
    programs := a.programs + 1
    first := a.first <|> some n
    last := some n
    oracleStates := a.oracleStates + o.states
    exhO := a.exhO + (if o.exhausted then 1 else 0) }
  let osigs := o.sigs.toList
  for π in perms (List.range P.codes.size) do
    a := { a with orders := a.orders + 1 }
    for k in ks do
      let s := explore V k P π fuelE
      -- signature sets are compared only when both searches completed
      let complete := !s.exhausted && !o.exhausted
      let cnt : Std.HashMap Sig Nat :=
        s.reports.foldl (fun h g => h.insert g ((h.getD g 0) + 1)) {}
      let missed := if complete then osigs.filter fun g => !cnt.contains g else []
      let extra := if complete then cnt.toList.filter fun (g, _) => !o.sigs.contains g else []
      let mult := if complete then cnt.toList.filter fun (_, c) => c > 1 else []
      a := { a with
        runs := a.runs + 1
        visited := a.visited + s.visited
        maxVisited := max a.maxVisited s.visited
        missed := a.missed + missed.length
        extra := a.extra + extra.length
        mult := a.mult + mult.length
        repeated := a.repeated + s.repeated
        dead := a.dead + s.dead
        exhE := a.exhE + (if s.exhausted then 1 else 0) }
      if a.fail.isNone then
        let kind? : Option (String × String) :=
          match s.firstRepeat, s.firstDead with
          | some g, _ => some ("repeatedVisit", g.str)
          | none, some g => some ("deadEnd", g.str)
          | none, none =>
            match missed, extra, mult with
            | g :: _, _, _ => some ("missed", g.str)
            | [], (g, _) :: _, _ => some ("extra", g.str)
            | [], [], (g, c) :: _ => some (s!"multiplicity>1 ({c})", g.str)
            | [], [], [] =>
              if s.exhausted then some ("exhaustedE", "-")
              else if o.exhausted then some ("exhaustedO", "-")
              else none
        match kind? with
        | some (kind, g) =>
          let isDiff := kind != "exhaustedE" && kind != "exhaustedO"
          a := { a with
            diff := isDiff
            fail := some (s!"RESULT: FAIL {kind} index {n} program {P.str} order {π} " ++
              s!"tie {k.str} sig {g}\n  explorer reported ({s.reports.size}, visited " ++
              s!"{s.visited}, guard-passing revisits {s.rvs.toList.map Rv.str}):\n    " ++
              sigsStr s.reports.toList ++ s!"\n  oracle ({osigs.length}, states {o.states}, " ++
              s!"exhausted {o.exhausted}):\n    " ++ sigsStr osigs) }
        | none => pure ()
  return a

/-- Exit code: 1 on a difference (structural, or signature sets of completed searches),
2 on exhaustion, 3 on a harness error (slice not fully processed, or empty), else 0. -/
def exitCode (a : Acc) (complete : Bool) : UInt32 :=
  if a.missed + a.extra + a.mult + a.repeated + a.dead > 0 || a.diff then 1
  else if a.exhE + a.exhO > 0 then 2
  else if !complete || a.programs == 0 then 3
  else 0

/-! Exhaustion test: a store program with `fuelE = 1` is exhaustion (exit 2), not a
difference; with enough fuel it is clean (exit 0). -/
#guard
  let a := checkProg .ref [.least] 1 1000 0 ⟨#[.store 1 .done]⟩ {}
  exitCode a true == 2 && a.missed + a.extra + a.mult == 0 && a.exhE == 1
#guard exitCode (checkProg .ref [.least] 1000 1000 0 ⟨#[.store 1 .done]⟩ {}) true == 0
-- oracle exhaustion likewise
#guard exitCode (checkProg .ref [.least] 1000 1 0 ⟨#[.store 1 (.store 0 .done)]⟩ {}) true == 2

def runSlice (b : Bound) (V : Variant) (ks : List TieK) (k m fuelE fuelO : Nat) :
    IO (Acc × Bool) := do
  let acc ← IO.mkRef ({} : Acc)
  let idx ← IO.mkRef 0
  let t0 ← IO.monoMsNow
  let body (P : Prog) : IO Bool := do
    let n ← idx.modifyGet fun n => (n, n + 1)
    if n % m != k then return true
    let a := checkProg V ks fuelE fuelO n P (← acc.get)
    acc.set a
    if a.programs % 1000 == 0 then
      let t1 ← IO.monoMsNow
      IO.eprintln s!"  {a.programs} programs (index {n}), {a.runs} runs, {(t1 - t0) / 1000} s"
    return a.fail.isNone
  let mut complete ← forGen b.T b.L b.N b.cap body
  if complete then
    for P in witnesses do
      if !(← body P) then complete := false; break
  return (← acc.get, complete)

def countBound (b : Bound) : IO Nat := do
  let c ← IO.mkRef 0
  let _ ← forGen b.T b.L b.N b.cap fun _ => do c.modify (· + 1); return true
  c.get

end Mixed.Check

open Mixed Mixed.Check in
def main (args : List String) : IO UInt32 := do
  let usage := "usage: count smoke|accept | run smoke|accept least|greatest|ctx|all " ++
    "ref|noReader|noMemEdges|badCanon k m fuelE fuelO"
  match args with
  | ["count", bn] =>
    match bounds.find? (·.name == bn) with
    | none => IO.println usage; return 3
    | some b =>
      let t0 ← IO.monoMsNow
      let n ← countBound b
      let t1 ← IO.monoMsNow
      IO.println s!"mode count bound {bn} T={b.T} L={b.L} N={b.N} cap={b.cap}\nprograms {n} generated + {witnesses.length} witnesses = {n + witnesses.length} entries"
      IO.println s!"time {(t1 - t0) / 1000} s"
      return 0
  | ["run", bn, ts, vs, ks, ms, fe, fo] =>
    match bounds.find? (·.name == bn), parseTie ts, parseVariant vs, ks.toNat?, ms.toNat?,
      fe.toNat?, fo.toNat? with
    | some b, some ties, some V, some k, some m, some fuelE, some fuelO =>
      if m == 0 || k ≥ m then IO.println usage; return 3
      let t0 ← IO.monoMsNow
      let (a, complete) ← runSlice b V ties k m fuelE fuelO
      let t1 ← IO.monoMsNow
      IO.println s!"mode run bound {bn} tie {ts} variant {vs} slice {k}/{m} fuelE {fuelE} fuelO {fuelO}"
      let ix := match a.first, a.last with
        | some f, some l => s!"{f}..{l}"
        | _, _ => "none"
      IO.println s!"programs {a.programs} (indices {ix}) orders {a.orders} runs {a.runs} visited {a.visited} maxVisited {a.maxVisited} oracleStates {a.oracleStates}"
      IO.println s!"missed {a.missed} extra {a.extra} multiplicity>1 {a.mult} repeatedVisit {a.repeated} deadEnd {a.dead} exhaustedE {a.exhE} exhaustedO {a.exhO}"
      let code := exitCode a complete
      match a.fail with
      | some f => IO.println f
      | none => IO.println (if code == 0 then "RESULT: no difference" else "RESULT: FAIL harness")
      IO.println s!"time {(t1 - t0) / 1000} s"
      return code
    | _, _, _, _, _, _, _ => IO.println usage; return 3
  | _ => IO.println usage; return 3
