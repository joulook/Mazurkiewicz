import Mazurkiewicz.Tla.Persist

/-!
# The state along a linear extension

`tla-popl`, Lemma 4.3. For a list `L` of token events, `writerBefore L c` is
the last event of `L` that writes the cell `c`, and the initialization event
if there is none; with `L` the events before a position of a linear extension
this is `ℓ_k(c)` of the text.

* (1) `after_eq_srcVal`: the state after the actions of `L` has, at `c`, the
  value of `writerBefore L c`. This holds for every list of events.
* (2) `IsLin.rf_eq_writerBefore`: the source of a read is the last earlier
  writer.
* (3) `IsLin.pred_eq_writerBefore`: so is the immediate predecessor of a
  writer.
* (4) `IsLin.writerBefore_eq_last`, `IsLin.after_eq_final`: at the end, the
  last writer is the greatest writer, and the state is the final state.

The text assumes (C1); a graph with a linear extension satisfies it, so the
statements assume only an execution graph and the linear extension.
`Graph.Valid.replay` proves the last claim of (4) again for consistent
graphs; here consistency is not assumed.
-/

noncomputable section

namespace Tla

variable {C V T : Type*}

open Classical in
/-- The last event of `L` that writes `c`, or the initialization event. -/
def writerBefore (L : List (TEv C V T)) (c : C) : Src C V T :=
  Graph.lastSrc (L.filter fun x => c ∈ dom x.wr)

/-- Lemma 4.3 (1): the state after the actions of a list of events has, at
each cell, the value of the last writer in the list. -/
theorem after_eq_srcVal (G : Graph C V T) (L : List (TEv C V T)) (c : C) :
    after G.s0 (L.map TEv.act) c = G.srcVal c (writerBefore L c) := by
  classical
  induction L using List.reverseRecOn with
  | nil => rfl
  | append_singleton L e ih =>
    rw [List.map_append, after_append]
    change upd (after G.s0 (L.map TEv.act)) e.wr c = _
    unfold writerBefore
    rw [List.filter_append]
    by_cases hc : c ∈ dom e.wr
    · have hf : [e].filter (fun x => decide (c ∈ dom x.wr)) = [e] := by simp [hc]
      obtain ⟨v, hv⟩ := hc
      rw [hf, Graph.lastSrc_append_singleton, upd_of_some hv]
      simp [Graph.srcVal, hv]
    · have hf : [e].filter (fun x => decide (c ∈ dom x.wr)) = [] := by simp [hc]
      rw [hf, List.append_nil, upd_of_notMem hc]
      exact ih

namespace Graph

variable {G : Graph C V T}

open Classical in
/-- An initial part of a linear extension lists the writers of a cell among
its events in coherence order. -/
theorem IsLin.filter_writers (hW : G.Wf) {L₁ L₂ : List (TEv C V T)}
    (hL : G.IsLin (L₁ ++ L₂)) (c : C) :
    L₁.filter (fun x => c ∈ dom x.wr) = (G.co c).filter (fun x => x ∈ L₁.toFinset) := by
  have hnd₁ : L₁.Nodup := (List.nodup_append.mp hL.1).1
  have hE : ∀ x ∈ L₁, x ∈ G.E := fun x hx => (hL.2.1 x).mp (List.mem_append_left _ hx)
  apply List.Perm.eq_of_pairwise (le := fun a b => (G.co c).Before a b)
  · intro a b _ _ hab hba
    exact absurd hba hab.asymm
  · refine (pairwise_iff_before (hnd₁.filter _)).mpr fun a b hab => ?_
    obtain ⟨hb, ha, hb'⟩ := List.before_filter_iff.mp hab
    rw [decide_eq_true_iff] at ha hb'
    have hac : a ∈ G.co c := (hW.co_mem c a).mpr ⟨hE a hb.1, ha⟩
    have hbc : b ∈ G.co c := (hW.co_mem c b).mpr ⟨hE b hb.2.1, hb'⟩
    rcases List.Before.total hac hbc hb.ne with h | h
    · exact h
    · have h1 := hL.2.2 b a (Or.inr ⟨c, Or.inr (Or.inl h)⟩)
      have h2 : (L₁ ++ L₂).Before a b := (before_append_left_iff hb.1 hb.2.1).mpr hb
      exact absurd h1 h2.asymm
  · refine (pairwise_iff_before ((hW.co_nodup c).filter _)).mpr fun a b hab => ?_
    exact (List.before_filter_iff.mp hab).1
  · refine (List.perm_ext_iff_of_nodup (hnd₁.filter _) ((hW.co_nodup c).filter _)).mpr fun x => ?_
    rw [List.mem_filter, List.mem_filter, decide_eq_true_iff, decide_eq_true_iff,
      List.mem_toFinset, hW.co_mem]
    constructor
    · rintro ⟨hx, hc⟩
      exact ⟨⟨hE x hx, hc⟩, hx⟩
    · rintro ⟨⟨-, hc⟩, hx⟩
      exact ⟨hx, hc⟩

open Classical in
/-- The last writer of a cell in the restriction to an initial part of a
linear extension is the last writer in the list. -/
theorem IsLin.restrict_last (hW : G.Wf) {L₁ L₂ : List (TEv C V T)}
    (hL : G.IsLin (L₁ ++ L₂)) (c : C) :
    (G.restrict L₁.toFinset).last c = writerBefore L₁ c := by
  unfold writerBefore
  rw [hL.filter_writers hW c]
  rfl

/-- Lemma 4.3 (2): the source of a read is the last earlier writer of the
cell in the linear extension. -/
theorem IsLin.rf_eq_writerBefore (hW : G.Wf) {L₁ L₂ : List (TEv C V T)} {e : TEv C V T}
    (hL : G.IsLin (L₁ ++ e :: L₂)) {c : C} (hc : c ∈ dom e.rd) :
    G.rf e c = some (writerBefore L₁ c) := by
  classical
  obtain ⟨he, heD, hmin⟩ := hL.split
  obtain ⟨w, hrf⟩ := (hW.rf_dom e c).mpr ⟨he, hc⟩
  have h := restrict_last_of_rf hW hL.isDown heD hmin hrf
  rw [hL.restrict_last hW c] at h
  rw [hrf, h]

/-- Lemma 4.3 (3): the immediate predecessor of a writer is the last earlier
writer of the cell in the linear extension. -/
theorem IsLin.pred_eq_writerBefore (hW : G.Wf) {L₁ L₂ : List (TEv C V T)} {e : TEv C V T}
    (hL : G.IsLin (L₁ ++ e :: L₂)) {c : C} (hc : c ∈ dom e.wr) :
    writerBefore L₁ c = G.pred c e := by
  classical
  obtain ⟨he, heD, hmin⟩ := hL.split
  have h := restrict_last_of_wr hW hL.isDown he heD hmin hc
  rw [hL.restrict_last hW c] at h
  exact h

/-- Lemma 4.3 (4): the last writer of a cell in a linear extension is its
greatest writer. -/
theorem IsLin.writerBefore_eq_last (hW : G.Wf) {L : List (TEv C V T)} (hL : G.IsLin L)
    (c : C) : writerBefore L c = G.last c := by
  classical
  have hL' : G.IsLin (L ++ []) := by simpa using hL
  rw [← hL'.restrict_last hW c]
  have hE : L.toFinset = G.E := by
    ext x
    rw [List.mem_toFinset]
    exact hL.2.1 x
  rw [hE, hW.restrict_self]

/-- Lemma 4.3 (4): the state after the actions of a linear extension is the
final state. -/
theorem IsLin.after_eq_final (hW : G.Wf) {L : List (TEv C V T)} (hL : G.IsLin L) :
    after G.s0 (L.map TEv.act) = G.final := by
  funext c
  rw [after_eq_srcVal, hL.writerBefore_eq_last hW c]
  rfl

end Graph

end Tla
