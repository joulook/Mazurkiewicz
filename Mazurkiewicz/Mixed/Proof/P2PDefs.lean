import Mazurkiewicz.Mixed.Proof.SuccC
import Mazurkiewicz.Must.ModelComb

/-!
# Mixed with point-to-point messages: definitions

Must's `p2p` conditions (`Must/ModelCond.lean`, `Must/ModelComb.lean`) on mixed graphs, together
with SC memory; the sends of the other models stay unordered.

* A channel is a pair (sender thread, destination thread). The order on the sends of a channel is
  the program order of the sender: `soP2P G a b` holds for `p2p` sends `a`, `b` with `po a b`
  (Must's `soP2P`, `[S^p2p]; po; [S^p2p]`); the conditions restrict it to sends with the same
  destination (`so|dst`).
* `CondB so`, `CondC so` (Must's `CondB`, `CondC`, for an arbitrary order `so`):
  (b) no unread send `s'` is `so|dst`-before a read send `s` whose value matches the receive of
  `s` (`[US]; so|dst; rf ∩ mval = ∅`);
  (c) `po; rf⁻¹; (so|dst; rf ∩ mval)` is irreflexive.
  Both are predicate-sensitive: a send whose value does not satisfy a receive's predicate does not
  constrain that receive (selective receive within a channel).
* `ConsP2P G := ConsSC G ∧ CondB soP2P ∧ CondC soP2P`. Only `p2p` sends are ordered; `asyn`,
  `cd` and `mbox` sends form a bag, as in Must's `Model.p2p`. A receive matches only sends of its
  own communication model (`Ev.Matches`) and names no sender.
* Executable: `consP2PB` (`consSCB` and the decided conditions), `usableP2PB`, `availP2PC`,
  `nextP2PC` (the first usable event in thread order), `tieP2PC T := T.pick consP2PB`,
  `succP2PC := succB consP2PB (tieP2PC T) (nextP2PC P)`, `exploreP2PC`. The search, the
  successor construction and the depth-first explorer are the generic ones; only the consistency
  test changes.
* `consP2PB_iff`: the test decides `ConsP2P` on supported, `co`-located graphs.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

variable {Q : Type}

namespace Ev

/-- `a` is a send of the communication model `m` (Must's `Ev.SendOf`). -/
def SendOf (m : Comm) (a : Ev Q) : Prop := a.lab.LiftM (fun l => l.IsSend ∧ l.model? = some m)

/-- The destination of a send (Must's `Lab.dst?`; `none` for other events). -/
def dst? (a : Ev Q) : Option Tid :=
  match a.lab with
  | .msg l => l.dst?
  | .mem _ => none

variable [Membership Val Q]

/-- The value of the send `s` satisfies the predicate of the receive `r` (Must's
`Ev.ValMatches`; false for memory events). -/
def ValMatches (s r : Ev Q) : Prop :=
  match s.lab, r.lab with
  | .msg ls, .msg lr => Must.Ev.ValMatches ⟨s.tid, s.idx, ls⟩ ⟨r.tid, r.idx, lr⟩
  | _, _ => False

instance (m : Comm) (a : Ev Q) : Decidable (a.SendOf m) := by
  unfold SendOf Lab.LiftM
  split <;> infer_instance

instance [∀ (v : Val) (q : Q), Decidable (v ∈ q)] (s r : Ev Q) : Decidable (ValMatches s r) := by
  unfold ValMatches
  split <;> infer_instance

end Ev

namespace Graph

variable [DecidableEq Q] [Membership Val Q] (G : Graph Q)

/-- The order of the `p2p` sends: program order between `p2p` sends (Must's `soP2P`). -/
def soP2P (a b : Ev Q) : Prop := a.SendOf .p2p ∧ b.SendOf .p2p ∧ G.po a b

/-- Condition (b) for the order `so` (Must's `CondB`): `[US]; so|dst; rf ∩ mval = ∅`. -/
def CondB (so : Ev Q → Ev Q → Prop) : Prop :=
  ∀ s' ∈ G.US, ∀ s ∈ G.events, ∀ r ∈ G.events,
    ¬ (so s' s ∧ s'.dst? = s.dst? ∧ G.rf r = some (.snd s) ∧ s'.ValMatches r)

/-- Condition (c) for the order `so` (Must's `CondC`): `po; rf⁻¹; (so|dst; rf ∩ mval)` is
irreflexive. -/
def CondC (so : Ev Q → Ev Q → Prop) : Prop :=
  ∀ r ∈ G.events, ∀ q ∈ G.events, ∀ s' ∈ G.events, ∀ s ∈ G.events,
    ¬ (G.po r q ∧ G.rf q = some (.snd s') ∧ so s' s ∧ s'.dst? = s.dst? ∧
      G.rf r = some (.snd s) ∧ s'.ValMatches r)

/-- The `p2p` conditions: (b) and (c) for `soP2P`. -/
def P2P : Prop := G.CondB G.soP2P ∧ G.CondC G.soP2P

/-- **Consistency with point-to-point messages**: SC with asynchronous messages, and the `p2p`
conditions. -/
def ConsP2P : Prop := Model.ConsSC G ∧ G.P2P

instance : DecidableRel G.soP2P := fun a b => by
  unfold soP2P
  infer_instance

variable [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

instance : Decidable G.P2P := by
  unfold P2P CondB CondC
  infer_instance

/-! ### The executable pieces -/

/-- The executable test of `ConsP2P`. -/
def consP2PB : Bool := G.consSCB && decide G.P2P

variable {G}

theorem consP2PB_iff (hS : G.Supp) (hC : G.CoLoc) : G.consP2PB = true ↔ G.ConsP2P := by
  rw [consP2PB, Bool.and_eq_true, consSCB_iff hS hC, decide_eq_true_iff]
  rfl

end Graph

variable [DecidableEq Q] [Membership Val Q] [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

/-- Usable with point-to-point messages, executable. -/
def usableP2PB (G : Graph Q) (e : Ev Q) : Bool :=
  !decide e.IsRecvB || decide (∃ s ∈ G.S, (G.add e (some (.snd s)) none none).consP2PB = true)

/-- The usable next events with point-to-point messages, in thread order, executable. -/
def availP2PC (P : Program Q) (G : Graph Q) : List (Ev Q) :=
  P.threads.filterMap fun t => (P.nextEv G t).filter (usableP2PB G)

/-- The first usable event in thread order, with point-to-point messages, executable. -/
def nextP2PC (P : Program Q) (G : Graph Q) : Option (Ev Q) := (availP2PC P G).head?

/-- The executable tie of a selection, with point-to-point messages. -/
def tieP2PC (T : Sel Q) : Tie Q := T.pick (fun G => G.consP2PB)

/-- The executable successor function with point-to-point messages. -/
def succP2PC (T : Sel Q) (P : Program Q) (c : Config Q) : Option (List (Config Q)) :=
  succB (fun G => G.consP2PB) (tieP2PC T) (nextP2PC P) c

/-- The executable explorer with point-to-point messages. -/
def exploreP2PC (T : Sel Q) (P : Program Q) (fuel : ℕ) : ResultX Q := exploreX (succP2PC T P) fuel

end Mixed.Pf
