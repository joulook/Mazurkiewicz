import Mazurkiewicz.Mixed.Proof.Step

/-!
# Mixed M2: preservation of the configuration invariant, `ReachX.sound`

Mirrors `Must/AlgInv.lean` (`Inv.revisit`, `StepM.inv`, `inv_init`) and `Must/AlgSound.lean`
(`ReachM.sound`, `reported_mem_sem`). Every result holds for every model `M` and tie `tie`.

* `Program.exec_congr`: `Exec` reads only the events and the sources and outcomes, not `co`.
* `Config.Inv.of_add_like`: the order fields of `Inv.add` for any graph with the events of the
  addition (used for `add` and `addAt`).
* `Config.Inv.addAt` (the non-revisit write step `nrW`).
* `Config.Inv.revisitS`, `Config.Inv.revisitW` (Must's `Inv.revisit`; the send revisit and the
  write revisit). As in Must, the well-formedness of the successor is not
  proved apart: it is a consequence of its consistency, which `StepX` checks.
* `StepX.inv`, `Config.inv_init`, `ReachX.sound` (every reached configuration satisfies the
  invariant, in particular it is consistent), `reported_mem_semX` (a reached configuration
  without next event is a consistent, full execution).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : Model Q} {P : Program Q} {tie : Tie Q}

/-- `Exec` does not read `co`. -/
theorem Program.exec_congr {G G' : Graph Q} (hev : G.events = G'.events) (hrf : G.rf = G'.rf)
    (hm : G.mrf = G'.mrf) (hnd : G.nd = G'.nd) : P.Exec G ↔ P.Exec G' := by
  obtain ⟨E, rf, mrf, nd, co⟩ := G
  obtain ⟨E', rf', mrf', nd', co'⟩ := G'
  simp only at hev hrf hm hnd
  subst hev hrf hm hnd
  exact Iff.rfl

namespace Config

variable {c H : Config Q} {r e : Ev Q}

/-- The order fields of `Inv.add`, for every graph with the events of the addition. -/
theorem Inv.of_add_like (hc : c.Inv M P) {t : Tid} {e : Ev Q} (hn : P.nextEv c.G t = some e)
    {c' : Config Q} (hord : c'.order = c.order ++ [e]) (hev : c'.G.events = insert e c.G.events)
    (hE : P.Exec c'.G) (hcons : M.cons c'.G) : c'.Inv M P := by
  have hidx := P.idx_of_nextEv hn
  have heG := hc.wf.not_mem_of_idx_eq_cnt hidx
  have heo : e ∉ c.order := fun h => heG ((hc.mem e).mp h)
  refine ⟨?_, ?_, ?_, M.wf _ hcons, hE, hcons⟩
  · rw [hord]
    refine List.nodup_append.mpr ⟨hc.nodup, List.nodup_singleton e, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact fun h => heo (h ▸ ha)
  · intro x
    rw [hord, hev]
    simp only [List.mem_append, List.mem_singleton, Finset.mem_insert, hc.mem]
    exact or_comm
  · rw [hord]
    refine List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ e, fun a ha b hb => ?_⟩
    · refine hc.po.imp_of_mem fun ha hb h h' => h ?_
      exact ⟨(hc.mem _).mp hb, (hc.mem _).mp ha, h'.2.2⟩
    · rw [List.mem_singleton] at hb
      subst hb
      rintro ⟨-, hb, ht, hi⟩
      rw [hev, Finset.mem_insert] at hb
      rcases hb with rfl | hb
      · omega
      · have := hc.wf.idx_lt_of_idx_eq_cnt hidx hb ht.symm
        omega

/-- The non-revisit write step keeps the invariant. -/
theorem Inv.addAt (hc : c.Inv M P) {t : Tid} {e : Ev Q} (hn : P.nextEv c.G t = some e)
    {wp : MSrc Q} (hcons : M.cons (c.G.addAt e wp)) : (c.addAt e wp).Inv M P :=
  hc.of_add_like hn rfl rfl
    ((Program.exec_congr rfl rfl rfl rfl).mp (Program.exec_add hc.exec hc.wf hn none none none))
    hcons

/-- The revisiting event is `po`-maximal in `H` when it is last in the order. -/
theorem Inv.po_max (hH : H.Inv M P) (hlast : ∀ x ∈ H.G.events, x ≠ e → H.pos x < H.pos e) :
    ∀ a, ¬ H.G.po e a := fun a h => by
  have h1 := hH.pos_lt h
  have hne : a ≠ e := by
    rintro rfl
    exact lt_irrefl _ h.2.2.2
  have h2 := hlast a h.2.1 hne
  omega

theorem mem_revisitCfgS_events {x : Ev Q} :
    x ∈ (H.revisitCfgS r e).G.events ↔ x ∈ H.G.events ∧ x ∉ H.del r e := by
  simp only [revisitCfgS, setRF, Graph.remove, restrict_events, Finset.mem_inter,
    Finset.mem_sdiff]
  tauto

theorem mem_revisitCfgW_events {wp : MSrc Q} (he : e ∈ H.G.events) {x : Ev Q} :
    x ∈ (H.revisitCfgW r e wp).G.events ↔ x ∈ H.G.events ∧ x ∉ H.del r e := by
  have hed : e ∉ H.del r e := fun h => (mem_del.mp h).2.1 rfl
  simp only [revisitCfgW, setMRF, Graph.addAt, Graph.remove, restrict_events, Finset.mem_insert,
    Finset.mem_inter, Finset.mem_sdiff]
  constructor
  · rintro (rfl | ⟨h1, -, h2⟩)
    · exact ⟨he, hed⟩
    · exact ⟨h1, fun h => h2 (Or.inr h)⟩
  · rintro ⟨h1, h2⟩
    by_cases hx : x = e
    · exact Or.inl hx
    · exact Or.inr ⟨h1, h1, fun h => h.elim hx h2⟩

/-- The order fields of a revisit successor: the order of `H` filtered to the kept events other
than `e`, followed by `e` (Must's `Inv.revisit`, first three fields). -/
theorem Inv.revisit_order (hH : H.Inv M P) (he : e ∈ H.G.events) (hmax : ∀ a, ¬ H.G.po e a)
    {c' : Config Q}
    (hord : c'.order = H.order.filter (fun d => decide (d ∉ H.del r e ∧ d ≠ e)) ++ [e])
    (hev : ∀ x, x ∈ c'.G.events ↔ x ∈ H.G.events ∧ x ∉ H.del r e) :
    c'.order.Nodup ∧ (∀ x, x ∈ c'.order ↔ x ∈ c'.G.events) ∧
      c'.order.Pairwise (fun a b => ¬ c'.G.po b a) := by
  have hed : e ∉ H.del r e := fun h => (mem_del.mp h).2.1 rfl
  have hpo : ∀ a b, c'.G.po a b → H.G.po a b := fun a b h =>
    ⟨((hev a).mp h.1).1, ((hev b).mp h.2.1).1, h.2.2⟩
  rw [hord]
  refine ⟨?_, fun x => ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨hH.nodup.filter _, List.nodup_singleton e,
      fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    have := (List.mem_filter.mp ha).2
    simp only [decide_eq_true_eq] at this
    exact this.2
  · rw [hev x]
    simp only [List.mem_append, List.mem_filter, List.mem_singleton, decide_eq_true_eq, hH.mem]
    constructor
    · rintro (⟨h1, h2, -⟩ | rfl)
      · exact ⟨h1, h2⟩
      · exact ⟨he, hed⟩
    · rintro ⟨h1, h2⟩
      by_cases hx : x = e
      · exact Or.inr hx
      · exact Or.inl ⟨h1, h2, hx⟩
  · refine List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ e, fun a _ b hb => ?_⟩
    · exact (hH.po.filter _).imp fun h h' => h (hpo _ _ h')
    · rw [List.mem_singleton] at hb
      subst hb
      exact fun h' => hmax a (hpo _ _ h')

/-- The send revisit successor satisfies the invariant when it is consistent (Must's
`Inv.revisit`). -/
theorem Inv.revisitS (hH : H.Inv M P) (he : e ∈ H.G.events)
    (hlast : ∀ x ∈ H.G.events, x ≠ e → H.pos x < H.pos e) (hnp : ¬ H.G.porf r e)
    (hcons : M.cons (H.revisitCfgS r e).G) : (H.revisitCfgS r e).Inv M P := by
  have hmax := hH.po_max hlast
  have hmem := fun x => (mem_revisitCfgS_events (H := H) (r := r) (e := e) (x := x))
  obtain ⟨h1, h2, h3⟩ := hH.revisit_order he hmax (c' := H.revisitCfgS r e) rfl hmem
  refine ⟨h1, h2, h3, M.wf _ hcons, ?_, hcons⟩
  refine P.exec_of_agree hH.exec fun x hx => ?_
  obtain ⟨hxH, hxD⟩ := (hmem x).mp hx
  refine ⟨hxH, fun y ht hi => ⟨?_, fun hy => ?_⟩⟩
  · exact ⟨fun hy => (hmem y).mpr ⟨hy, del_po hH ⟨hy, hxH, ht, hi⟩ hxD⟩,
      fun hy => ((hmem y).mp hy).1⟩
  · have hyD : y ∉ H.del r e := del_po hH ⟨hy, hxH, ht, hi⟩ hxD
    have hyr : y ≠ r := by
      rintro rfl
      exact hxD (po_del hH hnp ⟨hy, hxH, ht, hi⟩)
    have hyE : y ∈ H.G.events \ H.del r e := Finset.mem_sdiff.mpr ⟨hy, hyD⟩
    simp only [revisitCfgS, setRF, Graph.remove, restrict_rf, restrict_mrf, restrict_nd, hyE,
      ↓reduceIte, Function.update_of_ne hyr]
    simp

/-- The write revisit successor satisfies the invariant when it is consistent, for a write `e`
of `H` that is last in the order and a target `r` not causally before `e`. -/
theorem Inv.revisitW (hH : H.Inv M P) (he : e ∈ H.G.events)
    (hlast : ∀ x ∈ H.G.events, x ≠ e → H.pos x < H.pos e) (hnp : ¬ H.G.porf r e) {wp : MSrc Q}
    (hcons : M.cons (H.revisitCfgW r e wp).G) : (H.revisitCfgW r e wp).Inv M P := by
  have hmax := hH.po_max hlast
  have hmem := fun x => (mem_revisitCfgW_events (H := H) (r := r) (e := e) (wp := wp) he (x := x))
  obtain ⟨h1, h2, h3⟩ := hH.revisit_order he hmax (c' := H.revisitCfgW r e wp) rfl hmem
  refine ⟨h1, h2, h3, M.wf _ hcons, ?_, hcons⟩
  refine P.exec_of_agree hH.exec fun x hx => ?_
  obtain ⟨hxH, hxD⟩ := (hmem x).mp hx
  refine ⟨hxH, fun y ht hi => ⟨?_, fun hy => ?_⟩⟩
  · exact ⟨fun hy => (hmem y).mpr ⟨hy, del_po hH ⟨hy, hxH, ht, hi⟩ hxD⟩,
      fun hy => ((hmem y).mp hy).1⟩
  · have hyD : y ∉ H.del r e := del_po hH ⟨hy, hxH, ht, hi⟩ hxD
    have hyr : y ≠ r := by
      rintro rfl
      exact hxD (po_del hH hnp ⟨hy, hxH, ht, hi⟩)
    have hye : y ≠ e := by
      rintro rfl
      exact hmax x ⟨hy, hxH, ht, hi⟩
    have hyE : y ∈ H.G.events \ insert e (H.del r e) :=
      Finset.mem_sdiff.mpr ⟨hy, fun h => (Finset.mem_insert.mp h).elim hye hyD⟩
    simp only [revisitCfgW, setMRF, Graph.addAt, Graph.remove, restrict_rf, restrict_mrf, restrict_nd,
      hyE, ↓reduceIte, Function.update_of_ne hyr, Function.update_of_ne hye]
    simp

/-- The initial configuration satisfies the invariant. -/
theorem inv_init : (init : Config Q).Inv M P where
  nodup := List.nodup_nil
  mem := by simp [init, Graph.empty]
  po := List.Pairwise.nil
  wf := Graph.empty_wf
  exec := by simp [Program.Exec, init, Graph.empty]
  cons := M.empty

end Config

open Config

/-- The invariant is preserved by every algorithmic step (Must's `StepM.inv`). -/
theorem StepX.inv {c c' : Config Q} (h : StepX M tie P c c') (hc : c.Inv M P) :
    c'.Inv M P := by
  cases h with
  | nr h =>
    obtain ⟨t, ht⟩ := Model.exists_nextEv_of_nextP h.1
    obtain ⟨hn, h⟩ := h
    have hidx := P.idx_of_nextEv ht
    refine hc.add ht ?_
    rcases h with ⟨v, hN, hv, rfl, rfl, rfl⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, -, -, h⟩ |
      ⟨-, -, -, -, h⟩ | ⟨hL, rfl, rfl, rfl⟩
    · exact M.ext_nd _ _ v hc.cons hidx hN hv
    · exact h
    · exact h
    · exact h
    · exact M.ext_loc _ _ hc.cons hidx hL
  | nrW hn hx _ hcons =>
    obtain ⟨t, ht⟩ := Model.exists_nextEv_of_nextP hn
    exact hc.addAt ht hcons
  | revS hn hS hg hcons =>
    obtain ⟨t, ht⟩ := Model.exists_nextEv_of_nextP hn
    have hH := hc.add ht (M.ext_send _ _ hc.cons (P.idx_of_nextEv ht) hS)
    obtain ⟨h1, -, h3⟩ := add_facts hc ht
    exact hH.revisitS h1 h3 hg.nporf hcons
  | revW hn hx hg _ hcons =>
    obtain ⟨t, ht⟩ := Model.exists_nextEv_of_nextP hn
    have hH := hc.add ht (M.ext_write _ _ _ hc.cons (P.idx_of_nextEv ht) hx)
    obtain ⟨h1, -, h3⟩ := add_facts hc ht
    exact hH.revisitW h1 h3 hg.nporf hcons

/-- `ReachX.sound`: every reached configuration satisfies the invariant; in particular its graph
is a consistent (`M.cons`), well-formed execution of `P` (Must's `ReachM.sound`). -/
theorem ReachX.sound {c : Config Q} (h : ReachX M tie P c) : c.Inv M P := by
  induction h with
  | refl => exact inv_init
  | tail _ hs ih => exact hs.inv ih

/-- The semantics: well-formed, consistent, full executions of `P` (Must's `Sem`). -/
def Model.Sem (M : Model Q) (P : Program Q) (G : Graph Q) : Prop :=
  G.Wf ∧ P.Exec G ∧ M.cons G ∧ M.FullM P G

theorem Model.nextP_eq_none_iff {G : Graph Q} : M.nextP P G = none ↔ M.FullM P G :=
  List.head?_eq_none_iff

/-- A reached configuration without a next event has a graph in the semantics (Must's
`reported_mem_sem`). -/
theorem reported_mem_semX {c : Config Q} (h : ReachX M tie P c) (hn : M.nextP P c.G = none) :
    M.Sem P c.G := by
  have hc := h.sound
  exact ⟨hc.wf, hc.exec, hc.cons, Model.nextP_eq_none_iff.mp hn⟩

end Mixed.Pf
