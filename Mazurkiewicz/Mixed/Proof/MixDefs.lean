import Mazurkiewicz.Mixed.Proof.P2PDefs
import Mazurkiewicz.Mixed.Proof.ExecE

/-!
# Mixed with ordered messages per communication model: definitions

Each communication model has its own order on its sends, as in Must's combined model:

* `asyn`: unordered (a bag), as in SC with asynchronous messages;
* `p2p`: FIFO per sender and destination, the order being the program order of the sender
  (`soP2P`, `P2PDefs.lean`);
* `cd`: causally ordered: `soCD G a b` holds for `cd` sends `a`, `b` with `porf a b`, where
  `porf = (po ∪ rf ∪ mrf)⁺` includes memory reads-from;
* `mbox`: unordered here. Must's mailbox order is an existentially chosen strict total order on
  the mailbox sends containing `porf`; it is not part of this model, and a mailbox send is treated
  as an `asyn` send (no condition), so a mailbox receive takes any unread matching mailbox send.

The orders are partial: concurrent sends of one model are not ordered, and a selective receive
skips sends whose values do not satisfy its predicate (conditions (b), (c) only constrain sends
that match the receive). The conditions restrict each order to sends with the same destination.

* `Graph.ConsMix G := ConsSC G ∧ G.P2P ∧ G.CD` (conditions (b), (c) for `soP2P` and for `soCD`).
* `Graph.ConsOrd so G := ConsSC G ∧ CondB (so G) ∧ CondC (so G)` for an order `so`, and
  `soMix := soP2P ∪ soCD` (`ConsMix` is `ConsOrd soMix`).
* `Graph.soFifo`: `porf` between sends of the same model, for every model (the order used for
  conservativity over programs whose sends are all `cd`); `ConsFifo := ConsOrd soFifo`.
* `consMixX P G := ConsMix G ∧ P.Atomic G`: with exclusive accesses.
* Executable: `porfGB` (`porf` by iterated sets over the events), `soCDB`, `consMixB` (the
  conditions of `p2p` and of `cd` tested only if the graph has a send of that model),
  `consMixXB`; the usable test and the schedulers of a consistency test (`usableGB`, `nextGC`, and
  `nextGEC` with the mate rule); the explorers `exploreMixC` (search of `Model`) and
  `exploreMixEC` (search with exclusive accesses).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation

variable {Q : Type}

namespace Graph

variable [DecidableEq Q] [Membership Val Q] (G : Graph Q)

/-- The order of the `cd` sends: `porf` between `cd` sends (Must's `soCD`, with memory
reads-from in `porf`). -/
def soCD (a b : Ev Q) : Prop := a.SendOf .cd ∧ b.SendOf .cd ∧ G.porf a b

/-- The `cd` conditions: (b) and (c) for `soCD`. -/
def CD : Prop := G.CondB G.soCD ∧ G.CondC G.soCD

/-- **Consistency with ordered messages per model**: SC, the `p2p` conditions and the `cd`
conditions. -/
def ConsMix : Prop := Model.ConsSC G ∧ G.P2P ∧ G.CD

/-- SC with conditions (b), (c) for the order `so`. -/
def ConsOrd (so : Graph Q → Ev Q → Ev Q → Prop) : Prop :=
  Model.ConsSC G ∧ G.CondB (so G) ∧ G.CondC (so G)

/-- The union of the orders of `p2p` and `cd`. -/
def soMix (a b : Ev Q) : Prop := G.soP2P a b ∨ G.soCD a b

/-- `porf` between sends of the same model, for every model. -/
def soFifo (a b : Ev Q) : Prop := ∃ m, a.SendOf m ∧ b.SendOf m ∧ G.porf a b

/-- SC with every model causally ordered. -/
def ConsFifo : Prop := G.ConsOrd soFifo

end Graph

variable [DecidableEq Q] [Membership Val Q]

/-- Consistency with ordered messages per model and atomicity. -/
def consMixX (P : XProg Q) (G : Graph Q) : Prop := G.ConsMix ∧ P.Atomic G

/-! ### Executable tests -/

variable [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

namespace Graph

variable (G : Graph Q)

/-- `porf` from `a` to `b` by iterated sets over the event list `L`. -/
def porfL (L : List (Ev Q)) (a b : Ev Q) : Bool :=
  Condpor.Targets.reachNF (fun x y => decide (G.porfStep x y)) L L.length a b

theorem porfL_perm {L L' : List (Ev Q)} (hp : L.Perm L') (a b : Ev Q) :
    G.porfL L a b = G.porfL L' a b := by
  unfold porfL
  rw [Condpor.Targets.reachNF_eq, Condpor.Targets.reachNF_eq, hp.length_eq, reachN_perm _ hp]

/-- `porf`, executable. -/
def porfGB (a b : Ev Q) : Bool :=
  Quotient.liftOn G.events.val (fun L => G.porfL L a b) (fun _ _ hp => G.porfL_perm hp a b)

/-- `soCD`, executable. -/
def soCDB (a b : Ev Q) : Bool := decide (a.SendOf .cd ∧ b.SendOf .cd) && G.porfGB a b

/-- Condition (b) for `soCDB`, with the order tested last. -/
def CondBCD : Prop :=
  ∀ s' ∈ G.US, ∀ s ∈ G.events, ∀ r ∈ G.events,
    ¬ (G.rf r = some (.snd s) ∧ s'.dst? = s.dst? ∧ s'.ValMatches r ∧ G.soCDB s' s = true)

/-- Condition (c) for `soCDB`, with the order tested last. -/
def CondCCD : Prop :=
  ∀ r ∈ G.events, ∀ q ∈ G.events, ∀ s' ∈ G.events, ∀ s ∈ G.events,
    ¬ (G.po r q ∧ G.rf q = some (.snd s') ∧ G.rf r = some (.snd s) ∧ s'.dst? = s.dst? ∧
      s'.ValMatches r ∧ G.soCDB s' s = true)

instance : Decidable G.CondBCD := by unfold CondBCD; infer_instance

instance : Decidable G.CondCCD := by unfold CondCCD; infer_instance

/-- The executable test of `ConsMix`. -/
def consMixB : Bool :=
  G.consSCB && (!decide (∃ a ∈ G.events, a.SendOf .p2p) || decide G.P2P) &&
    (!decide (∃ a ∈ G.events, a.SendOf .cd) || decide (G.CondBCD ∧ G.CondCCD))

end Graph

/-- The executable test of `consMixX P`. -/
def consMixXB (P : XProg Q) (G : Graph Q) : Bool := G.consMixB && decide (AtomicC P G)

/-! ### Schedulers and explorers of a consistency test -/

/-- Usable, for the consistency test `consB`. -/
def usableGB (consB : Graph Q → Bool) (G : Graph Q) (e : Ev Q) : Bool :=
  !decide e.IsRecvB || decide (∃ s ∈ G.S, consB (G.add e (some (.snd s)) none none) = true)

/-- The first usable event in thread order, for the consistency test `consB`. -/
def nextGC (consB : Graph Q → Bool) (P : Program Q) (G : Graph Q) : Option (Ev Q) :=
  (P.threads.filterMap fun t => (P.nextEv G t).filter (usableGB consB G)).head?

/-- The scheduler with the mate rule, for the consistency test `consB`: the write of the first
prospective pair in thread order, if there is one; otherwise the first usable event. -/
def nextGEC (consB : Graph Q → Bool) (P : XProg Q) (G : Graph Q) : Option (Ev Q) :=
  (matesC P G).head?.or (nextGC consB P.toProgram G)

/-- The executable tie of a selection with ordered messages per model. -/
def tieMixC (T : Sel Q) : Tie Q := T.pick (fun G => G.consMixB)

/-- The scheduler with ordered messages per model. -/
def nextMixC (P : Program Q) (G : Graph Q) : Option (Ev Q) := nextGC (fun G => G.consMixB) P G

/-- The executable successor function with ordered messages per model. -/
def succMixC (T : Sel Q) (P : Program Q) (c : Config Q) : Option (List (Config Q)) :=
  succB (fun G => G.consMixB) (tieMixC T) (nextMixC P) c

/-- The executable explorer with ordered messages per model. -/
def exploreMixC (T : Sel Q) (P : Program Q) (fuel : ℕ) : ResultX Q := exploreX (succMixC T P) fuel

/-- The executable tie of a selection with ordered messages per model and atomicity. -/
def tieMixXC (T : Sel Q) (P : XProg Q) : Tie Q := T.pick (consMixXB P)

/-- The scheduler with the mate rule, with ordered messages per model and atomicity. -/
def nextMixEC (P : XProg Q) (G : Graph Q) : Option (Ev Q) := nextGEC (consMixXB P) P G

/-- The executable successor function of the search with exclusive accesses, with ordered
messages per model. -/
def succMixEC (T : Sel Q) (P : XProg Q) (c : Config Q) : Option (List (Config Q)) :=
  succB (consMixXB P) (tieMixXC T P) (nextMixEC P) c

/-- The executable explorer of the search with exclusive accesses, with ordered messages per
model. -/
def exploreMixEC (T : Sel Q) (P : XProg Q) (fuel : ℕ) : ResultX Q :=
  exploreX (succMixEC T P) fuel

end Mixed.Pf
