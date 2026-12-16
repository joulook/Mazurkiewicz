import Mazurkiewicz.Mixed.Proof.ExclBasic
import Mazurkiewicz.Mixed.Proof.Loop

/-!
# Mixed with exclusive accesses: the structural model, availability, soundness

* `Model.wfM`: the structural model, whose consistency is well-formedness. `Config.Inv` for it is
  `Config.InvS` (`Config.invS_iff`), so the invariant lemmas of `Step.lean` and `Inv.lean` apply
  to graphs that need not be consistent, such as the guard graph `c + e` of a revisit step.
* `availM_stableX`: `availM_stable` for `ModelX`.
* `guard_invS`, `InvS.revisitS_invE`, `InvS.revisitW_invE`: the guard graph is structurally sound,
  and a consistent revisit successor of a structurally sound guard graph satisfies `InvE`.
* `ReachE.sound`, `reported_mem_semE`: soundness of the search with exclusive accesses.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation Graph

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

open Config

/-! ### Availability -/

section Avail

variable {M : ModelX Q} {R : Program Q}

/-- `availM_stable` with the prefix relation given by its parts. -/
theorem availM_stableX {G G' : Graph Q} (hG : M.cons G) (hE : R.Exec G) (hG' : M.cons G')
    (hE' : R.Exec G') (hp : G.IsPrefixOf G') {e : Ev Q} (he : e ∈ M.availM R G)
    (heG' : e ∉ G'.events) : e ∈ M.availM R G' :=
  availM_stable (Pfx.of_isPrefixOf hG' hE' hp) he heG'

end Avail

/-! ### Soundness -/

section Sound

variable {M : ModelX Q} {P : XProg Q} {tie : Tie Q}

theorem Config.InvE.init : (Config.init : Config Q).InvE M P.toProgram := inv_init

/-- The invariant is preserved by every step (`StepX.inv`). -/
theorem StepE.invE {c c' : Config Q} (h : StepE M tie P c c') (hc : c.InvE M P.toProgram) :
    c'.InvE M P.toProgram := by
  cases h with
  | @nr e src msrc out h =>
    obtain ⟨hn, -⟩ := schedSel_nextE.nextEv_of_next h.1
    have hidx := P.idx_of_nextEv hn
    have hcons : M.cons (c.G.add e src msrc out) := by
      rcases h.2 with ⟨v, hN, hv, rfl, rfl, rfl⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, -, -, h⟩ |
        ⟨-, -, -, -, h⟩ | ⟨hL, rfl, rfl, rfl⟩
      · exact M.ext_nd _ _ v hc.cons hidx hN hv
      · exact h
      · exact h
      · exact h
      · exact M.ext_loc _ _ hc.cons hidx hL
    exact (invS_iff.mpr (hc.inv.add hn (M.wf _ hcons))).invE hcons
  | nrW hn hx _ hcons =>
    obtain ⟨hn, -⟩ := schedSel_nextE.nextEv_of_next hn
    exact (invS_iff.mpr (hc.inv.addAt hn (M.wf _ hcons))).invE hcons
  | revS hn hS hg hcons =>
    obtain ⟨hn, -⟩ := schedSel_nextE.nextEv_of_next hn
    obtain ⟨hH, -⟩ := guard_invS hc hn (Or.inl hS)
    obtain ⟨h1, -, h3⟩ := add_facts hc.inv hn
    exact hH.revisitS_invE h1 h3 hg.nporf hcons
  | revW hn hx hg _ hcons =>
    obtain ⟨hn, -⟩ := schedSel_nextE.nextEv_of_next hn
    obtain ⟨hH, -⟩ := guard_invS hc hn (Or.inr hx.isWrite)
    obtain ⟨h1, -, h3⟩ := add_facts hc.inv hn
    exact hH.revisitW_invE h1 h3 hg.nporf hcons

/-- **Soundness** (`ReachX.sound`): every reached configuration satisfies the invariant; its graph
is a well-formed, consistent execution. -/
theorem ReachE.sound {c : Config Q} (h : ReachE M tie P c) : c.InvE M P.toProgram := by
  induction h with
  | refl => exact Config.InvE.init
  | tail _ hs ih => exact hs.invE ih

/-- A reached configuration without a next event has a graph in the semantics
(`reported_mem_semX`). -/
theorem reported_mem_semE {c : Config Q} (h : ReachE M tie P c) (hn : M.nextE P c.G = none) :
    M.SemE P.toProgram c.G := by
  have hI := h.sound
  exact ⟨hI.wf, hI.exec, hI.cons, nextE_eq_none_iff.mp hn⟩

end Sound

end Mixed.Pf
