import Mazurkiewicz.Tla.AppendCons
import Mazurkiewicz.Tla.ListAux

/-!
# Extension of a prefix by a minimal event

`tla-popl`, Theorem 5.2 (target-directed extension): for a consistent graph
`G`, a prefix-closed set `D` of its events and an event `e` outside `D` all
of whose predecessors are in `D`, the action of `e` is an action of the
system at the final state of the restriction to `D`, and appending it gives
the restriction to `D ∪ {e}`.
-/

noncomputable section

namespace Tla

variable {C V T : Type*}

namespace Graph

variable {G : Graph C V T} {D : Finset (TEv C V T)} {e : TEv C V T}

@[simp] theorem restrict_s0 (G : Graph C V T) (D : Finset (TEv C V T)) :
    (G.restrict D).s0 = G.s0 := rfl

@[simp] theorem restrict_E (G : Graph C V T) (D : Finset (TEv C V T)) :
    (G.restrict D).E = D := rfl

theorem srcVal_restrict (D : Finset (TEv C V T)) (c : C) (w : Src C V T) :
    (G.restrict D).srcVal c w = G.srcVal c w := by
  cases w <;> rfl

theorem mem_restrict_co {c : C} {y : TEv C V T} :
    y ∈ (G.restrict D).co c ↔ y ∈ G.co c ∧ y ∈ D := by
  classical
  simp [restrict]

/-- An event outside a prefix-closed set has no successor in it. -/
theorem IsDown.not_base (hD : G.IsDown D) (he : e ∉ D) {y : TEv C V T} (hy : y ∈ D) :
    ¬ G.base e y :=
  fun h => he (hD.2 h hy)

/-- The last writer of a read cell in the restriction is the source. -/
theorem restrict_last_of_rf (hW : G.Wf) (hD : G.IsDown D) (heD : e ∉ D)
    (hmin : ∀ x, G.base x e → x ∈ D) {c : C} {w : Src C V T} (hrf : G.rf e c = some w) :
    (G.restrict D).last c = w := by
  classical
  unfold Graph.last
  cases w with
  | init =>
    rw [lastSrc_eq_init_iff]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y hy
    obtain ⟨hyc, hyD⟩ := mem_restrict_co.mp hy
    have hne : e ≠ y := fun h => heD (h ▸ hyD)
    exact hD.not_base heD hyD (Or.inr ⟨c, Or.inr (Or.inr ⟨hne, hyc, Or.inl hrf⟩)⟩)
  | ev w₀ =>
    have hw₀D : w₀ ∈ D := hmin w₀ (Or.inr ⟨c, Or.inl hrf⟩)
    have hw₀c : w₀ ∈ G.co c := (hW.co_mem c w₀).mpr (hW.rf_src e c w₀ hrf)
    have hnd : ((G.restrict D).co c).Nodup := by
      simpa [restrict] using (hW.co_nodup c).filter _
    have hlast : ((G.restrict D).co c).getLast? = some w₀ := by
      apply getLast?_eq_of_not_before hnd (mem_restrict_co.mpr ⟨hw₀c, hw₀D⟩)
      intro y hy hb
      obtain ⟨hyc, hyD⟩ := mem_restrict_co.mp hy
      have hne : e ≠ y := fun h => heD (h ▸ hyD)
      have hb' : (G.co c).Before w₀ y := by
        have hb2 : ((G.co c).filter fun z => decide (z ∈ D)).Before w₀ y := hb
        exact (List.before_filter_iff.mp hb2).1
      exact hD.not_base heD hyD
        (Or.inr ⟨c, Or.inr (Or.inr ⟨hne, hyc, Or.inr ⟨w₀, hrf, hb'⟩⟩)⟩)
    simp [lastSrc, hlast]

/-- The last writer of a written cell in the restriction is the predecessor. -/
theorem restrict_last_of_wr (hW : G.Wf) (hD : G.IsDown D) (he : e ∈ G.E) (heD : e ∉ D)
    (hmin : ∀ x, G.base x e → x ∈ D) {c : C} (hc : c ∈ dom e.wr) :
    (G.restrict D).last c = G.pred c e := by
  classical
  unfold Graph.last pred
  congr 1
  have hec : e ∈ G.co c := (hW.co_mem c e).mpr ⟨he, hc⟩
  change (G.co c).filter (fun y => decide (y ∈ D)) = _
  apply filter_eq_takeWhile_ne (hW.co_nodup c) hec
  intro y hy
  rw [decide_eq_true_iff]
  constructor
  · intro hyD
    have hne : y ≠ e := fun h => heD (h ▸ hyD)
    rcases List.Before.total hy hec hne with h | h
    · exact h
    · exact absurd (Or.inr ⟨c, Or.inr (Or.inl h)⟩) (hD.not_base heD hyD)
  · intro h
    exact hmin y (Or.inr ⟨c, Or.inr (Or.inl h)⟩)

/-- Theorem 5.2, first part: the action of a minimal event outside a prefix is
an action of the system at the final state of the prefix. -/
theorem isAct_restrict {M : System C V T} (hG : G.Valid M) (hD : G.IsDown D) (he : e ∈ G.E)
    (heD : e ∉ D) (hmin : ∀ x, G.base x e → x ∈ D) : M.IsAct (G.restrict D).final e.act := by
  obtain ⟨s, hs⟩ := hG.cons.c3 e he
  have hag : Agrees e.rd (G.restrict D).final := by
    intro c v hv
    obtain ⟨w, hw, hval⟩ := hG.cons.c2 e he c v hv
    change (G.restrict D).srcVal c ((G.restrict D).last c) = v
    rw [restrict_last_of_rf hG.wf hD heD hmin hw, srcVal_restrict]
    exact hval
  refine ⟨M.fs2 hs hag, fun hag' => ?_⟩
  obtain ⟨c, v, hv, hne⟩ := hG.cons.c4 e he
  apply hne
  have h1 : (G.restrict D).final c = v := hag' c v hv
  change (G.restrict D).srcVal c ((G.restrict D).last c) = v at h1
  rwa [restrict_last_of_wr hG.wf hD he heD hmin ⟨v, hv⟩, srcVal_restrict] at h1

/-- The number of events of the token of a minimal event in the prefix is the
index of the event. -/
theorem restrict_count (hW : G.Wf) (hD : G.IsDown D) (he : e ∈ G.E) (heD : e ∉ D)
    (hmin : ∀ x, G.base x e → x ∈ D) : (G.restrict D).count e.tok = e.idx := by
  classical
  unfold count
  have himg : ((G.restrict D).evsOf e.tok).image TEv.idx = Finset.range e.idx := by
    ext i
    rw [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxD, hxt⟩ := mem_evsOf.mp hx
      have hxD' : x ∈ D := hxD
      have hxE : x ∈ G.E := hD.1 hxD'
      by_contra hlt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hlt) with h | h
      · exact hD.not_base heD hxD' (Or.inl ⟨he, hxE, hxt.symm, h⟩)
      · exact heD ((hW.idx_inj e he x hxE hxt.symm h) ▸ hxD')
    · intro hi
      obtain ⟨x, hxE, hxt, hxi⟩ := hW.idx_dense e he i hi
      have hxD : x ∈ D := hmin x (Or.inl ⟨hxE, he, hxt, hxi ▸ hi⟩)
      exact ⟨x, mem_evsOf.mpr ⟨hxD, hxt⟩, hxi⟩
  have hinj : Set.InjOn TEv.idx (↑((G.restrict D).evsOf e.tok) : Set (TEv C V T)) := by
    intro x hx y hy hxy
    obtain ⟨hxD, hxt⟩ := mem_evsOf.mp hx
    obtain ⟨hyD, hyt⟩ := mem_evsOf.mp hy
    exact hW.idx_inj x (hD.1 hxD) y (hD.1 hyD) (hxt.trans hyt.symm) hxy
  rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_range]

/-- The event that the append adds is the minimal event itself. -/
theorem restrict_newEv (hW : G.Wf) (hD : G.IsDown D) (he : e ∈ G.E) (heD : e ∉ D)
    (hmin : ∀ x, G.base x e → x ∈ D) : (G.restrict D).newEv e.act = e := by
  apply TEv.ext
  · rfl
  · exact restrict_count hW hD he heD hmin
  · rfl
  · rfl

open Classical in
/-- Theorem 5.2, second part: appending the action of a minimal event to the
prefix gives the restriction to the prefix with the event. -/
theorem restrict_app (hW : G.Wf) (hD : G.IsDown D) (he : e ∈ G.E) (heD : e ∉ D)
    (hmin : ∀ x, G.base x e → x ∈ D) :
    (G.restrict D).app e.act = G.restrict (insert e D) := by
  classical
  have hnew := restrict_newEv hW hD he heD hmin
  apply Graph.ext
  · rfl
  · change insert ((G.restrict D).newEv e.act) D = insert e D
    rw [hnew]
  · funext x c
    by_cases hx : x = e
    · subst hx
      by_cases hc : c ∈ dom x.rd
      · obtain ⟨w, hw⟩ := (hW.rf_dom x c).mpr ⟨he, hc⟩
        have h1 : ((G.restrict D).app x.act).rf ((G.restrict D).newEv x.act) c
            = some ((G.restrict D).last c) := app_rf_new_of_mem hc
        rw [hnew, restrict_last_of_rf hW hD heD hmin hw] at h1
        rw [h1]
        simp [restrict, hw]
      · have h1 : ((G.restrict D).app x.act).rf ((G.restrict D).newEv x.act) c = none :=
          app_rf_new_of_notMem hc
        rw [hnew] at h1
        have h2 : G.rf x c = none := by
          cases h : G.rf x c with
          | none => rfl
          | some w => exact absurd ((hW.rf_dom x c).mp ⟨w, h⟩).2 hc
        rw [h1]
        simp [restrict, h2]
    · have hx' : x ≠ (G.restrict D).newEv e.act := by rw [hnew]; exact hx
      rw [app_rf_old hx']
      simp [restrict, hx]
  · funext c
    by_cases hc : c ∈ dom e.wr
    · have hec : e ∈ G.co c := (hW.co_mem c e).mpr ⟨he, hc⟩
      rw [app_co_of_mem (G := G.restrict D) (a := e.act) hc, hnew]
      have h1 : (G.restrict D).co c = (G.co c).takeWhile fun y => decide (y ≠ e) := by
        change (G.co c).filter (fun y => decide (y ∈ D)) = _
        apply filter_eq_takeWhile_ne (hW.co_nodup c) hec
        intro y hy
        rw [decide_eq_true_iff]
        constructor
        · intro hyD
          have hne : y ≠ e := fun h => heD (h ▸ hyD)
          rcases List.Before.total hy hec hne with h | h
          · exact h
          · exact absurd (Or.inr ⟨c, Or.inr (Or.inl h)⟩) (hD.not_base heD hyD)
        · intro h
          exact hmin y (Or.inr ⟨c, Or.inr (Or.inl h)⟩)
      rw [h1]
      symm
      change (G.co c).filter (fun y => decide (y ∈ insert e D)) = _
      apply filter_eq_takeWhile_ne_append (hW.co_nodup c) hec
      intro y hy
      rw [decide_eq_true_iff, Finset.mem_insert]
      constructor
      · rintro (h | hyD)
        · exact Or.inr h
        · have hne : y ≠ e := fun h => heD (h ▸ hyD)
          rcases List.Before.total hy hec hne with h | h
          · exact Or.inl h
          · exact absurd (Or.inr ⟨c, Or.inr (Or.inl h)⟩) (hD.not_base heD hyD)
      · rintro (h | h)
        · exact Or.inr (hmin y (Or.inr ⟨c, Or.inr (Or.inl h)⟩))
        · exact Or.inl h
    · have hec : e ∉ G.co c := fun h => hc ((hW.co_mem c e).mp h).2
      rw [app_co_of_notMem (G := G.restrict D) (a := e.act) hc]
      change (G.co c).filter (fun y => decide (y ∈ D)) =
        (G.co c).filter (fun y => decide (y ∈ insert e D))
      apply List.filter_congr
      intro y hy
      have hne : y ≠ e := fun h => hec (h ▸ hy)
      simp [hne]

end Graph

end Tla
