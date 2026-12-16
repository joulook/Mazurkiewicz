import Mazurkiewicz.Mixed.Proof.ExecE
import Mazurkiewicz.Mixed.Proof.ExclLock

/-!
# Mixed with exclusive accesses: runs of the executable explorer on the witness programs

Evaluation (`#eval`), not proof. For each witness program `XW1`–`XW13` of `ExclLock.lean` and
each selection (`least`, `greatest`, `ctx`), `runE` gives (exhausted, visits, reports, dead ends,
reports with a blocked thread); `showE` lists the reported graphs. A thread is blocked in a
reported graph if it has a `block` or `error` event or a blocking receive that reads `⊥`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf.ExclWitness

open Mixed.Pf

/-- A thread of the graph is blocked. -/
def blockedB (G : Graph VPred) (l : List (Ev VPred)) : Bool :=
  l.any fun e => match e.lab with
    | .msg .block => true
    | .msg .error => true
    | .msg (.recv a _) => a.blocking && decide (G.rf e = some .bot)
    | _ => false

/-- One run: (exhausted, visits, reports, dead ends, blocked reports). -/
def runE (T : Sel VPred) (P : XProg VPred) (fuel : Nat := 100000) :
    Bool × Nat × Nat × Nat × Nat :=
  let R := exploreEC T P fuel
  (R.exhausted, R.visited, R.reported.length, R.dead,
    (R.reported.filter fun c => blockedB c.G c.order).length)

/-- An event as `t.i`. -/
def evId (e : Ev VPred) : String := s!"{e.tid}.{e.idx}"

/-- A label, short. -/
def labS : Lab VPred → String
  | .mem (.read x) => s!"R{x}"
  | .mem (.write x v) => s!"W{x}:={v}"
  | .msg (.send _ t v) => s!"S(to {t}, {v})"
  | .msg (.recv a _) => if a.blocking then "RcvB" else "RcvNB"
  | .msg (.nd _) => "ND"
  | .msg .block => "BLOCK"
  | .msg .error => "ERROR"

/-- An event with its source and returned value. -/
def evS (P : XProg VPred) (G : Graph VPred) (e : Ev VPred) : String :=
  let src := match G.rf e, G.mrf e with
    | some .bot, _ => " <- bot"
    | some (.snd s), _ => s!" <- {evId s}"
    | none, some .init => " <- init"
    | none, some (.w w) => s!" <- {evId w}"
    | none, none => ""
  let ex := if P.ex e.tid (G.traceBefore P.init e.tid e.idx) then "x" else ""
  s!"{evId e}:{ex}{labS e.lab}{src} ret {G.ret P.init e}"

/-- A reported graph: its events in thread order, and the coherence order of locations 0, 1. -/
def graphS (P : XProg VPred) (c : Config VPred) : String :=
  let evs := c.order.mergeSort (fun a b => a.tid < b.tid || (a.tid == b.tid && a.idx ≤ b.idx))
  let co := [0, 1].map fun x => s!"co{x}=[{", ".intercalate ((c.G.co x).map evId)}]"
  s!"{"; ".intercalate (evs.map (evS P c.G))} | {" ".intercalate co}{if blockedB c.G c.order then " BLOCKED" else ""}"

/-- The reported graphs of the run with the least selection. -/
def showE (P : XProg VPred) (fuel : Nat := 100000) : List String :=
  (exploreEC .least P fuel).reported.map (graphS P)

/-- The three selections. -/
def sels : List (String × Sel VPred) := [("least", .least), ("greatest", .greatest), ("ctx", .ctx)]

/-- The witnesses with their hand-derived numbers of terminal graphs. -/
def witnesses : List (String × XProg VPred × Nat) :=
  [("XW1", XW1, 2), ("XW2", XW2, 6), ("XW3", XW3, 6), ("XW4", XW4, 6), ("XW5", XW5, 2),
   ("XW6", XW6, 2), ("XW7", XW7, 2), ("XW8", XW8, 4), ("XW9", XW9, 2), ("XW10", XW10, 2),
   ("XW11", XW11, 1), ("XW12", XW12, 1), ("XW13", XW13, 3)]

/-- The table: per witness and selection, the run and whether the number of reports equals the
hand-derived number. -/
def tableE : List String :=
  witnesses.flatMap fun (n, P, h) => sels.map fun (s, T) =>
    let r := runE T P
    s!"{n} {s}: exhausted {r.1} visits {r.2.1} reports {r.2.2.1} dead {r.2.2.2.1} blocked {r.2.2.2.2} hand {h} {if r.2.2.1 == h then "EQUAL" else "DIFFERENT"}"

#eval tableE

#eval witnesses.map fun (n, P, _) => (n, showE P)

end Mixed.Pf.ExclWitness
