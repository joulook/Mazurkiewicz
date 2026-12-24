import Mazurkiewicz.Mixed.Proof.SchedCounter
import Mazurkiewicz.Mixed.Proof.RunE

/-!
# Mixed with exclusive accesses: runs with other schedulers (checked by `#guard`)

The verified successor function `succB` run on the witness programs `XW1`–`XW13` of
`ExclLock.lean`, with each selection (`least`, `greatest`, `ctx`) and with schedulers other than
`nextE`: the first available event in reverse thread order (`schedRevC`), the `|G|`-th available
event cyclically (`nextRotC`), and reverse or forward thread order by the parity of the number of
events with a source (`schedParC`); each with the mate rule (`withMatesC`) and without it. A run
passes (`okRun`) if it is not exhausted, reports as many configurations as the hand-derived number
of terminal graphs, with pairwise distinct printed graphs, and visits pairwise distinct printed
graphs. `graphS` prints the events with their sources and outcomes and the coherence orders of
locations `0` and `1`, the only locations of the witnesses.

* With the mate rule every run passes.
* Without the mate rule every run passes except `XW4` with `nextRotC` and with `schedParC`, which
  report four of the six graphs (`XW4_rot_incomplete` proves the case of `nextRotC`).
-/

set_option linter.hashCommand false

namespace Mixed.Pf.ExclWitness

open Mixed.Pf
open Must (VPred)

/-- The first available event in reverse thread order. -/
def schedRevC (P : XProg VPred) (G : Graph VPred) : Option (Ev VPred) :=
  (availXC P G).reverse.head?

/-- Forward or reverse thread order, by the parity of the number of events with a source. -/
def schedParC (P : XProg VPred) (G : Graph VPred) : Option (Ev VPred) :=
  let h := (G.events.filter (fun e => (G.mrf e).isSome || (G.rf e).isSome)).card
  if h % 2 == 0 then (availXC P G).head? else (availXC P G).reverse.head?

/-- The explorer with the scheduler `sch`. -/
def runWith (sch : XProg VPred → Graph VPred → Option (Ev VPred)) (T : Sel VPred)
    (P : XProg VPred) : ResultX VPred :=
  exploreX (succB (consSCXB P) (tieXC T P) (sch P)) 100000

/-- (exhausted, visits, distinct visited graphs, reports, distinct reported graphs, dead ends). -/
def statsWith (sch : XProg VPred → Graph VPred → Option (Ev VPred)) (T : Sel VPred)
    (P : XProg VPred) : Bool × Nat × Nat × Nat × Nat × Nat :=
  let R := runWith sch T P
  (R.exhausted, R.visited, (R.seen.map (graphS P)).eraseDups.length, R.reported.length,
    (R.reported.map (graphS P)).eraseDups.length, R.dead)

/-- The run passes for the hand-derived number `h` of terminal graphs. -/
def okRun (sch : XProg VPred → Graph VPred → Option (Ev VPred)) (T : Sel VPred)
    (P : XProg VPred) (h : Nat) : Bool :=
  let s := statsWith sch T P
  !s.1 && s.2.2.1 == s.2.1 && s.2.2.2.1 == h && s.2.2.2.2.1 == h

/-- Every witness with every selection passes. -/
def okAll (sch : XProg VPred → Graph VPred → Option (Ev VPred))
    (ws : List (String × XProg VPred × Nat) := witnesses) : Bool :=
  ws.all fun (_, P, h) => sels.all fun (_, T) => okRun sch T P h

/-! ### With the mate rule -/

#guard okAll nextEC
#guard okAll fun P => withMatesC P (schedRevC P)
#guard okAll fun P => withMatesC P (nextRotC P)
#guard okAll fun P => withMatesC P (schedParC P)

/-! ### Without the mate rule -/

#guard okAll nextXPC
#guard okAll schedRevC
#guard okAll nextRotC (witnesses.filter (·.1 != "XW4"))
#guard okAll schedParC (witnesses.filter (·.1 != "XW4"))

-- `XW4` without the mate rule: four of six graphs reported, every visit distinct.
#guard sels.all fun (_, T) => statsWith nextRotC T XW4 = (false, 25, 25, 4, 4, 4)
#guard sels.all fun (_, T) => statsWith schedParC T XW4 = (false, 23, 23, 4, 4, 3)

end Mixed.Pf.ExclWitness
