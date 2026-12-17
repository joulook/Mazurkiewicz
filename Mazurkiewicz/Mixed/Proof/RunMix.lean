import Mazurkiewicz.Mixed.Proof.MixDefs
import Mazurkiewicz.Mixed.Proof.MixWitness

/-!
# Mixed with ordered messages per model: runs of the executable explorers

Evaluation (`#eval`), not proof. For each witness of `MixWitness.lean` (each model of a
parametric one) and of `ExclLock.lean` (XW1–XW13), and each selection (`least`, `greatest`,
`ctx`): the explorer of `Model.mix` (`exploreMixC`) on the plain program (witnesses without
exclusive accesses) and the explorer with exclusive accesses (`exploreMixEC`). Each row gives
(exhausted, visits, reports) and compares the reports with the hand-derived number.
-/

set_option linter.style.longLine false

namespace Mixed.Pf.MixWitness

open Mixed.Pf
open Must (VPred)

/-- A communication model, short. -/
def commS : Comm → String
  | .asyn => "asyn"
  | .p2p => "p2p"
  | .cd => "cd"
  | .mbox => "mbox"

/-- An event as `t.i`. -/
def evId (e : Ev VPred) : String := s!"{e.tid}.{e.idx}"

/-- A label, short. -/
def labS : Lab VPred → String
  | .mem (.read x) => s!"R{x}"
  | .mem (.write x v) => s!"W{x}:={v}"
  | .msg (.send m t v) => s!"S{commS m}(to {t}, {v})"
  | .msg (.recv a _) => s!"{if a.blocking then "RcvB" else "RcvNB"}{commS a.model}"
  | .msg (.nd _) => "ND"
  | .msg .block => "BLOCK"
  | .msg .error => "ERROR"

/-- An event with its source. -/
def evS (G : Graph VPred) (e : Ev VPred) : String :=
  let src := match G.rf e, G.mrf e with
    | some .bot, _ => " <- bot"
    | some (.snd s), _ => s!" <- {evId s}"
    | none, some .init => " <- init"
    | none, some (.w w) => s!" <- {evId w}"
    | none, none => ""
  s!"{evId e}:{labS e.lab}{src}"

/-- A reported graph: its events in thread order. -/
def graphS (c : Config VPred) : String :=
  let evs := c.order.mergeSort (fun a b => a.tid < b.tid || (a.tid == b.tid && a.idx ≤ b.idx))
  "; ".intercalate (evs.map (evS c.G))

/-- A run: (exhausted, visits, reports). -/
def runR (R : ResultX VPred) : Bool × Nat × Nat := (R.exhausted, R.visited, R.reported.length)

/-- The three selections. -/
def sels : List (String × Sel VPred) := [("least", .least), ("greatest", .greatest), ("ctx", .ctx)]

def verdict (r : Bool × Nat × Nat) (h : Nat) : String :=
  s!"exhausted {r.1} visits {r.2.1} reports {r.2.2} hand {h} {if r.2.2 == h && !r.1 then "EQUAL" else "DIFFERENT"}"

/-- The table of the plain explorer. -/
def tablePlain : List String :=
  plainW.flatMap fun (n, P, h) => sels.map fun (s, T) =>
    s!"{n} mix-explorer {s}: {verdict (runR (exploreMixC T P.toProgram 100000)) h}"

/-- The table of the explorer with exclusive accesses. -/
def tableExcl : List String :=
  (plainW ++ exclW).flatMap fun (n, P, h) => sels.map fun (s, T) =>
    s!"{n} mixX-explorer {s}: {verdict (runR (exploreMixEC T P 100000)) h}"

/-- The number of rows with a different number of reports. -/
def nDiffL (l : List String) : Nat := (l.filter (fun x => x.endsWith "DIFFERENT")).length

#eval show IO Unit from do
  for l in tablePlain do IO.println l
  IO.println s!"plain rows {tablePlain.length}, different {nDiffL tablePlain}"

#eval show IO Unit from do
  for l in tableExcl do IO.println l
  IO.println s!"exclusive rows {tableExcl.length}, different {nDiffL tableExcl}"

#eval show IO Unit from do
  for (n, P) in [("PW13-cd", PW13X .cd), ("PW15", PW15X), ("PW16", PW16X)] do
    for g in (exploreMixC .least P.toProgram 100000).reported.map graphS do IO.println s!"{n}: {g}"

end Mixed.Pf.MixWitness
