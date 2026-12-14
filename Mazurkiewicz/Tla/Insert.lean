import Mazurkiewicz.Tla.Persist

/-!
# Insertion at a prefix

`tla-popl`, Theorem 5.7. Let `G` be consistent, `D` a prefix-closed set of
its events and `a` an action of the system at the final state of the
restriction to `D`. The events outside `D` that have the token of `a`, or that
read or write a cell that `a` writes, are removed (`removed`), together with
their `hb`-successors; the other events are kept (`kept`). There is exactly
one graph that consists of the kept events and the event of `a`, has the
append of `a` to the restriction as a prefix, keeps the sources and the
coherence order of the kept events, and has the event of `a` as the last
writer of the cells that `a` writes (`InsSpec`); it is consistent
(`insertion`, `InsSpec.unique`).

The graph is given explicitly (`ins`). The text obtains it as the graph of a
run; here consistency is proved by adding the kept events outside `D` one by
one, each by an append (`ins_app`, `ins_isAct`, `ins_valid`).

Uniqueness needs only that the other graph is an execution graph, not that it
is consistent.
-/

noncomputable section

namespace Tla

variable {C V T : Type*}

/-- The event `x` is not touched by the action `a`: it has another token, and
it neither reads nor writes a cell that `a` writes. -/
def Free (a : Action C V T) (x : TEv C V T) : Prop :=
  x.tok ≠ a.tok ∧ ∀ c, c ∈ dom a.wr → c ∉ dom x.rd ∧ c ∉ dom x.wr

namespace Graph

variable {G : Graph C V T} {D D' : Finset (TEv C V T)} {a : Action C V T}

/-! ### Small facts -/

theorem restrict_rf_of_mem {x : TEv C V T} {c : C} (h : x ∈ D) :
    (G.restrict D).rf x c = G.rf x c := by
  classical
  exact ite_eq_left h

theorem restrict_rf_of_notMem {x : TEv C V T} {c : C} (h : x ∉ D) :
    (G.restrict D).rf x c = none := by
  classical
  exact ite_eq_right h

theorem Wf.rf_eq_none (hW : G.Wf) {x : TEv C V T} {c : C} (h : ¬ (x ∈ G.E ∧ c ∈ dom x.rd)) :
    G.rf x c = none := by
  cases h' : G.rf x c with
  | none => rfl
  | some w => exact absurd ((hW.rf_dom x c).mp ⟨w, h'⟩) h

/-- An execution graph is a prefix of itself. -/
theorem Wf.isPrefix_refl (hW : G.Wf) : G.IsPrefix G :=
  ⟨G.E, ⟨Finset.Subset.refl _, fun _ _ hab _ => (hW.base_mem hab).1⟩, hW.restrict_self.symm⟩

/-! ### The removed and the kept events -/

open Classical in
/-- The set `A` of Theorem 5.7: the events outside `D` with the token of `a`,
or that read or write a cell that `a` writes. -/
def removed (G : Graph C V T) (D : Finset (TEv C V T)) (a : Action C V T) :
    Finset (TEv C V T) :=
  G.E.filter fun x =>
    x ∉ D ∧ (x.tok = a.tok ∨ ∃ c, c ∈ dom a.wr ∧ (c ∈ dom x.rd ∨ c ∈ dom x.wr))

open Classical in
/-- The set `K` of Theorem 5.7: the events that are not in `A` and are not
`hb`-after an event of `A`. -/
def kept (G : Graph C V T) (D : Finset (TEv C V T)) (a : Action C V T) :
    Finset (TEv C V T) :=
  G.E.filter fun y => ∀ x ∈ G.removed D a, x ≠ y ∧ ¬ G.hb x y

theorem mem_removed {x : TEv C V T} :
    x ∈ G.removed D a ↔
      x ∈ G.E ∧ x ∉ D ∧ (x.tok = a.tok ∨ ∃ c, c ∈ dom a.wr ∧ (c ∈ dom x.rd ∨ c ∈ dom x.wr)) := by
  classical
  unfold removed
  rw [Finset.mem_filter]

theorem mem_kept {y : TEv C V T} :
    y ∈ G.kept D a ↔ y ∈ G.E ∧ ∀ x ∈ G.removed D a, x ≠ y ∧ ¬ G.hb x y := by
  classical
  unfold kept
  rw [Finset.mem_filter]

/-- Theorem 5.7: `K` is prefix-closed. -/
theorem kept_isDown (hW : G.Wf) : G.IsDown (G.kept D a) := by
  refine ⟨fun y hy => (mem_kept.mp hy).1, fun y z hyz hz => ?_⟩
  have hz' : z ∈ G.kept D a := hz
  refine Finset.mem_coe.mpr (mem_kept.mpr ⟨(hW.base_mem hyz).1, fun x hx => ⟨?_, ?_⟩⟩)
  · intro hxy
    rw [hxy] at hx
    exact ((mem_kept.mp hz').2 y hx).2 (Relation.TransGen.single hyz)
  · intro hxy
    exact ((mem_kept.mp hz').2 x hx).2 (Relation.TransGen.tail hxy hyz)

/-- Theorem 5.7: `D ⊆ K`. -/
theorem subset_kept (hD : G.IsDown D) : D ⊆ G.kept D a := by
  intro y hy
  refine mem_kept.mpr ⟨hD.1 hy, fun x hx => ⟨?_, ?_⟩⟩
  · intro hxy
    exact (mem_removed.mp hx).2.1 (hxy ▸ hy)
  · intro hxy
    exact (mem_removed.mp hx).2.1 (hD.2.transGen hxy hy)

/-- A kept event outside `D` is not touched by `a`. -/
theorem free_of_kept {x : TEv C V T} (hxK : x ∈ G.kept D a) (hxD : x ∉ D) : Free a x := by
  obtain ⟨hxE, hx⟩ := mem_kept.mp hxK
  have key : ¬ (x.tok = a.tok ∨ ∃ c, c ∈ dom a.wr ∧ (c ∈ dom x.rd ∨ c ∈ dom x.wr)) :=
    fun h => (hx x (mem_removed.mpr ⟨hxE, hxD, h⟩)).1 rfl
  exact ⟨fun ht => key (Or.inl ht), fun c hc =>
    ⟨fun hr => key (Or.inr ⟨c, hc, Or.inl hr⟩), fun hw => key (Or.inr ⟨c, hc, Or.inr hw⟩)⟩⟩

/-- Theorem 5.7, last claim: if nothing is removed, all events are kept. -/
theorem kept_eq_of_removed_eq_empty (h : G.removed D a = ∅) : G.kept D a = G.E := by
  ext y
  rw [mem_kept, h]
  simp

/-- The event of `a` is not a kept event. -/
theorem newEv_notMem_kept (hW : G.Wf) (hD : G.IsDown D) :
    (G.restrict D).newEv a ∉ G.kept D a := by
  intro h
  by_cases he : (G.restrict D).newEv a ∈ D
  · exact (hD.restrict_wf hW).newEv_notMem a he
  · exact (free_of_kept h he).1 rfl

/-! ### The inserted graph -/

open Classical in
/-- The graph with the events `D'` of `G` and the event of `a` inserted after
`D`: the event of `a` reads from the last writers of the restriction to `D`,
and it is the last writer of the cells that `a` writes. For `D' = K` this is
the graph `H` of Theorem 5.7. -/
def ins (G : Graph C V T) (D : Finset (TEv C V T)) (a : Action C V T)
    (D' : Finset (TEv C V T)) : Graph C V T where
  s0 := G.s0
  E := insert ((G.restrict D).newEv a) D'
  rf := fun x c =>
    if x = (G.restrict D).newEv a then
      (if c ∈ dom a.rd then some ((G.restrict D).last c) else none)
    else (G.restrict D').rf x c
  co := fun c =>
    if c ∈ dom a.wr then (G.restrict D').co c ++ [(G.restrict D).newEv a]
    else (G.restrict D').co c

/-- With `D' = D` the inserted graph is the append. -/
theorem ins_self : G.ins D a D = (G.restrict D).app a := rfl

open Classical in
theorem ins_rf_new {c : C} :
    (G.ins D a D').rf ((G.restrict D).newEv a) c =
      if c ∈ dom a.rd then some ((G.restrict D).last c) else none :=
  ite_eq_left rfl

theorem ins_rf_old {x : TEv C V T} {c : C} (hx : x ≠ (G.restrict D).newEv a) :
    (G.ins D a D').rf x c = (G.restrict D').rf x c := by
  classical
  exact ite_eq_right hx

theorem ins_co_of_mem {c : C} (hc : c ∈ dom a.wr) :
    (G.ins D a D').co c = (G.restrict D').co c ++ [(G.restrict D).newEv a] := by
  classical
  exact ite_eq_left hc

theorem ins_co_of_notMem {c : C} (hc : c ∉ dom a.wr) :
    (G.ins D a D').co c = (G.restrict D').co c := by
  classical
  exact ite_eq_right hc

/-- Outside the cells that `a` writes, the inserted graph has the final state
of the restriction. -/
theorem ins_final_of_notMem {c : C} (hc : c ∉ dom a.wr) :
    (G.ins D a D').final c = (G.restrict D').final c := by
  change (G.ins D a D').srcVal c (lastSrc ((G.ins D a D').co c)) =
    (G.restrict D').srcVal c (lastSrc ((G.restrict D').co c))
  rw [ins_co_of_notMem hc]
  cases lastSrc ((G.restrict D').co c) <;> rfl

theorem ins_count {τ : T} (hτ : τ ≠ a.tok) :
    (G.ins D a D').count τ = (G.restrict D').count τ := by
  classical
  unfold count
  congr 1
  ext y
  rw [mem_evsOf, mem_evsOf]
  change y ∈ insert ((G.restrict D).newEv a) D' ∧ y.tok = τ ↔ y ∈ D' ∧ y.tok = τ
  rw [Finset.mem_insert]
  constructor
  · rintro ⟨h | h, ht⟩
    · have : τ = a.tok := by
        subst h
        exact ht.symm
      exact absurd this hτ
    · exact ⟨h, ht⟩
  · rintro ⟨h, ht⟩
    exact ⟨Or.inr h, ht⟩

variable {x : TEv C V T}

/-- The event that an append of the action of a free minimal event adds is the
event. -/
theorem ins_newEv (hW : G.Wf) (hD' : G.IsDown D') (hx : x ∈ G.E) (hxD : x ∉ D')
    (hmin : ∀ y, G.base y x → y ∈ D') (hfree : Free a x) :
    (G.ins D a D').newEv x.act = x := by
  apply TEv.ext
  · rfl
  · change (G.ins D a D').count x.tok = x.idx
    rw [ins_count hfree.1]
    exact restrict_count hW hD' hx hxD hmin
  · rfl
  · rfl

open Classical in
/-- Appending the action of a free minimal event outside `D'` to the inserted
graph on `D'` gives the inserted graph on `D'` with the event. -/
theorem ins_app (hW : G.Wf) (hD' : G.IsDown D') (hx : x ∈ G.E) (hxD : x ∉ D')
    (hmin : ∀ y, G.base y x → y ∈ D') (hfree : Free a x) :
    (G.ins D a D').app x.act = G.ins D a (insert x D') := by
  have hnew : (G.ins D a D').newEv x.act = x := ins_newEv hW hD' hx hxD hmin hfree
  have hne : x ≠ (G.restrict D).newEv a := fun h => hfree.1 (by rw [h]; rfl)
  have happ := restrict_app hW hD' hx hxD hmin
  have hnew' := restrict_newEv hW hD' hx hxD hmin
  apply Graph.ext
  · rfl
  · change insert ((G.ins D a D').newEv x.act) (insert ((G.restrict D).newEv a) D') =
      insert ((G.restrict D).newEv a) (insert x D')
    rw [hnew]
    exact Finset.insert_comm _ _ _
  · funext y c
    by_cases hy : y = x
    · rw [hy]
      have hrhs : (G.ins D a (insert x D')).rf x c = G.rf x c := by
        rw [ins_rf_old hne, restrict_rf_of_mem (Finset.mem_insert_self x D')]
      rw [hrhs]
      by_cases hc : c ∈ dom x.rd
      · obtain ⟨w, hw⟩ := (hW.rf_dom x c).mpr ⟨hx, hc⟩
        have h1 : ((G.ins D a D').app x.act).rf ((G.ins D a D').newEv x.act) c =
            some ((G.ins D a D').last c) := app_rf_new_of_mem hc
        rw [hnew] at h1
        have hca : c ∉ dom a.wr := fun h => (hfree.2 c h).1 hc
        have h2 : (G.ins D a D').last c = (G.restrict D').last c := by
          unfold Graph.last
          rw [ins_co_of_notMem hca]
        rw [h1, h2, restrict_last_of_rf hW hD' hxD hmin hw, hw]
      · have h1 : ((G.ins D a D').app x.act).rf ((G.ins D a D').newEv x.act) c = none :=
          app_rf_new_of_notMem hc
        rw [hnew] at h1
        rw [h1, hW.rf_eq_none (fun hh => hc hh.2)]
    · have hy' : y ≠ (G.ins D a D').newEv x.act := by rw [hnew]; exact hy
      rw [app_rf_old hy']
      by_cases hye : y = (G.restrict D).newEv a
      · rw [hye, ins_rf_new, ins_rf_new]
      · rw [ins_rf_old hye, ins_rf_old hye]
        by_cases hyD : y ∈ D'
        · rw [restrict_rf_of_mem hyD, restrict_rf_of_mem (Finset.mem_insert_of_mem hyD)]
        · rw [restrict_rf_of_notMem hyD,
            restrict_rf_of_notMem (fun h => (Finset.mem_insert.mp h).elim hy hyD)]
  · funext c
    have hco : ((G.restrict D').app x.act).co c = (G.restrict (insert x D')).co c := by
      rw [happ]
    by_cases hcx : c ∈ dom x.wr
    · have hca : c ∉ dom a.wr := fun h => (hfree.2 c h).2 hcx
      rw [app_co_of_mem (G := G.ins D a D') (a := x.act) hcx, hnew, ins_co_of_notMem hca,
        ins_co_of_notMem hca, ← hco, app_co_of_mem (G := G.restrict D') (a := x.act) hcx, hnew']
    · rw [app_co_of_notMem (G := G.restrict D') (a := x.act) hcx] at hco
      rw [app_co_of_notMem (G := G.ins D a D') (a := x.act) hcx]
      by_cases hca : c ∈ dom a.wr
      · rw [ins_co_of_mem hca, ins_co_of_mem hca, hco]
      · rw [ins_co_of_notMem hca, ins_co_of_notMem hca, hco]

/-- The action of a free minimal event outside `D'` is an action of the system
at the final state of the inserted graph on `D'`. -/
theorem ins_isAct {M : System C V T} (hG : G.Valid M) (hD' : G.IsDown D') (hx : x ∈ G.E)
    (hxD : x ∉ D') (hmin : ∀ y, G.base y x → y ∈ D') (hfree : Free a x) :
    M.IsAct (G.ins D a D').final x.act := by
  apply (isAct_restrict hG hD' hx hxD hmin).congr
  intro c hc
  apply ins_final_of_notMem
  rcases hc with hc | hc
  · exact fun h => (hfree.2 c h).1 hc
  · exact fun h => (hfree.2 c h).2 hc

/-- The inserted graph on a prefix-closed set of free events around `D` is
consistent, and the append of `a` to the restriction to `D` is a prefix of it. -/
theorem ins_valid {M : System C V T} (hG : G.Valid M) (hD : G.IsDown D)
    (ha : M.IsAct (G.restrict D).final a) :
    ∀ D' : Finset (TEv C V T), D ⊆ D' → G.IsDown D' → (∀ x ∈ D', x ∉ D → Free a x) →
      (G.ins D a D').Valid M ∧ ((G.restrict D).app a).IsPrefix (G.ins D a D') := by
  classical
  intro D'
  induction D' using Finset.strongInduction with
  | H D' ih =>
    intro hsub hD' hfree
    by_cases hne : (D' \ D).Nonempty
    · obtain ⟨x, hx, hmax⟩ := hG.cons.c1.exists_maximal (D' \ D) hne
      obtain ⟨hxD', hxD⟩ := Finset.mem_sdiff.mp hx
      have hxE : x ∈ G.E := hD'.1 hxD'
      have hD'' : G.IsDown (D'.erase x) := by
        refine ⟨fun y hy => hD'.1 (Finset.mem_of_mem_erase hy), fun y z hyz hz => ?_⟩
        have hz' : z ∈ D'.erase x := hz
        have hzD' : z ∈ D' := Finset.mem_of_mem_erase hz'
        have hyD' : y ∈ D' := hD'.2 hyz hzD'
        refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, hyD'⟩)
        intro hyx
        rw [hyx] at hyz
        by_cases hzD : z ∈ D
        · exact hxD (hD.2 hyz hzD)
        · exact hmax z (Finset.mem_sdiff.mpr ⟨hzD', hzD⟩) hyz
      have hxD'' : x ∉ D'.erase x := Finset.notMem_erase x D'
      have hmin : ∀ y, G.base y x → y ∈ D'.erase x := fun y hy =>
        Finset.mem_erase.mpr ⟨fun h => hG.cons.c1.irrefl x (h ▸ hy), hD'.2 hy hxD'⟩
      have hsub' : D ⊆ D'.erase x := fun y hy =>
        Finset.mem_erase.mpr ⟨fun h => hxD (h ▸ hy), hsub hy⟩
      obtain ⟨hV, hP⟩ := ih (D'.erase x) (Finset.erase_ssubset hxD') hsub' hD''
        (fun y hy hyD => hfree y (Finset.mem_of_mem_erase hy) hyD)
      have hfx := hfree x hxD' hxD
      have happ := ins_app (D := D) hG.wf hD'' hxE hxD'' hmin hfx
      rw [Finset.insert_erase hxD'] at happ
      rw [← happ]
      obtain ⟨hV', hP', -⟩ := hV.app (ins_isAct hG hD'' hxE hxD'' hmin hfx)
      exact ⟨hV', hP.trans hP'⟩
    · have hEq : D' = D :=
        Finset.Subset.antisymm
          (fun y hy => by
            by_contra h
            exact hne ⟨y, Finset.mem_sdiff.mpr ⟨hy, h⟩⟩) hsub
      rw [hEq, ins_self]
      have hV := (hG.restrict hD).app ha
      exact ⟨hV.1, hV.1.wf.isPrefix_refl⟩

/-! ### Theorem 5.7 -/

open Classical in
/-- The properties of the graph `H` of Theorem 5.7, other than consistency. -/
structure InsSpec (G : Graph C V T) (D : Finset (TEv C V T)) (a : Action C V T)
    (H : Graph C V T) : Prop where
  /-- `H` is an execution graph -/
  wf : H.Wf
  /-- its events are the kept events and the event of `a` -/
  events : H.E = insert ((G.restrict D).newEv a) (G.kept D a)
  /-- the append of `a` to the restriction to `D` is a prefix -/
  pre : ((G.restrict D).app a).IsPrefix H
  /-- the kept events have their sources -/
  rf : ∀ x ∈ G.kept D a, ∀ c ∈ dom x.rd, H.rf x c = G.rf x c
  /-- the coherence orders coincide on the kept events -/
  co : ∀ c, (H.co c).filter (· ∈ G.kept D a) = (G.co c).filter (· ∈ G.kept D a)
  /-- the event of `a` is the last writer of the cells that `a` writes -/
  last : ∀ c ∈ dom a.wr, H.last c = .ev ((G.restrict D).newEv a)

/-- Theorem 5.7, existence: the inserted graph on the kept events is
consistent and has the listed properties. -/
theorem insertion {M : System C V T} (hG : G.Valid M) (hD : G.IsDown D)
    (ha : M.IsAct (G.restrict D).final a) :
    G.IsDown (G.kept D a) ∧ D ⊆ G.kept D a ∧ (G.ins D a (G.kept D a)).Valid M ∧
      InsSpec G D a (G.ins D a (G.kept D a)) := by
  classical
  have hK := kept_isDown (D := D) (a := a) hG.wf
  have hsub := subset_kept (a := a) hD
  have hnot := newEv_notMem_kept (a := a) hG.wf hD
  obtain ⟨hV, hP⟩ := ins_valid hG hD ha (G.kept D a) hsub hK (fun x hx hxD => free_of_kept hx hxD)
  have h1 : ∀ c, ((G.restrict (G.kept D a)).co c).filter (fun y => decide (y ∈ G.kept D a)) =
      (G.co c).filter (fun y => decide (y ∈ G.kept D a)) := by
    intro c
    change ((G.co c).filter _).filter _ = _
    rw [List.filter_filter]
    simp
  refine ⟨hK, hsub, hV, hV.wf, rfl, hP, ?_, ?_, ?_⟩
  · intro x hx c _
    have hne : x ≠ (G.restrict D).newEv a := fun h => hnot (h ▸ hx)
    rw [ins_rf_old hne, restrict_rf_of_mem hx]
  · intro c
    by_cases hc : c ∈ dom a.wr
    · rw [ins_co_of_mem hc, List.filter_append, h1 c]
      simp [hnot]
    · rw [ins_co_of_notMem hc]
      exact h1 c
  · intro c hc
    change lastSrc ((G.ins D a (G.kept D a)).co c) = _
    rw [ins_co_of_mem hc]
    exact lastSrc_append_singleton _ _

/-- Theorem 5.7, uniqueness: an execution graph with the listed properties is
the inserted graph on the kept events. -/
theorem InsSpec.unique (hW : G.Wf) (hD : G.IsDown D) {H : Graph C V T} (h : InsSpec G D a H) :
    H = G.ins D a (G.kept D a) := by
  classical
  have hnot : (G.restrict D).newEv a ∉ G.kept D a := newEv_notMem_kept hW hD
  obtain ⟨D₀, -, heq⟩ := h.pre
  have heD₀ : (G.restrict D).newEv a ∈ D₀ := by
    have hE : ((G.restrict D).app a).E = D₀ := by rw [heq]; rfl
    rw [← hE]
    exact mem_app_E.mpr (Or.inl rfl)
  apply Graph.ext
  · have hs : ((G.restrict D).app a).s0 = (H.restrict D₀).s0 := by rw [heq]
    exact hs.symm
  · exact h.events
  · funext x c
    by_cases hx : x = (G.restrict D).newEv a
    · rw [hx, ins_rf_new]
      have h1 : ((G.restrict D).app a).rf ((G.restrict D).newEv a) c =
          (H.restrict D₀).rf ((G.restrict D).newEv a) c := by rw [heq]
      have h2 : (H.restrict D₀).rf ((G.restrict D).newEv a) c =
          H.rf ((G.restrict D).newEv a) c := restrict_rf_of_mem heD₀
      rw [← h2, ← h1]
      by_cases hc : c ∈ dom a.rd
      · rw [app_rf_new_of_mem hc, ite_eq_left hc]
      · rw [app_rf_new_of_notMem hc, ite_eq_right hc]
    · rw [ins_rf_old hx]
      by_cases hxK : x ∈ G.kept D a
      · rw [restrict_rf_of_mem hxK]
        by_cases hc : c ∈ dom x.rd
        · exact h.rf x hxK c hc
        · rw [h.wf.rf_eq_none (fun hh => hc hh.2), hW.rf_eq_none (fun hh => hc hh.2)]
      · rw [restrict_rf_of_notMem hxK]
        apply h.wf.rf_eq_none
        rintro ⟨hxE, -⟩
        rw [h.events] at hxE
        rcases Finset.mem_insert.mp hxE with h' | h'
        · exact hx h'
        · exact hxK h'
  · funext c
    have hfilter : (G.restrict (G.kept D a)).co c =
        (H.co c).filter (fun y => decide (y ∈ G.kept D a)) := (h.co c).symm
    by_cases hc : c ∈ dom a.wr
    · rw [ins_co_of_mem hc]
      obtain ⟨hne, hl⟩ := lastSrc_eq_ev (h.last c hc)
      obtain ⟨l, hl'⟩ : ∃ l, H.co c = l ++ [(G.restrict D).newEv a] :=
        ⟨(H.co c).dropLast, by rw [← hl]; exact (List.dropLast_append_getLast hne).symm⟩
      have hnd := h.wf.co_nodup c
      rw [hl'] at hnd
      have hall : ∀ y ∈ l, y ∈ G.kept D a := by
        intro y hy
        have hyc : y ∈ H.co c := by rw [hl']; exact List.mem_append_left _ hy
        have hyE := ((h.wf.co_mem c y).mp hyc).1
        rw [h.events] at hyE
        rcases Finset.mem_insert.mp hyE with h' | h'
        · exfalso
          rw [h'] at hy
          exact (List.nodup_append.mp hnd).2.2 _ hy _ (List.mem_singleton_self _) rfl
        · exact h'
      rw [hfilter, hl', List.filter_append,
        List.filter_eq_self.mpr (fun y hy => by simpa using hall y hy)]
      simp [hnot]
    · rw [ins_co_of_notMem hc, hfilter]
      symm
      apply List.filter_eq_self.mpr
      intro y hy
      obtain ⟨hyE, hyc⟩ := (h.wf.co_mem c y).mp hy
      rw [h.events] at hyE
      rcases Finset.mem_insert.mp hyE with h' | h'
      · exfalso
        rw [h'] at hyc
        exact hc hyc
      · simpa using h'

/-- Theorem 5.7: there is exactly one consistent graph with the listed
properties. -/
theorem insertion_existsUnique {M : System C V T} (hG : G.Valid M) (hD : G.IsDown D)
    (ha : M.IsAct (G.restrict D).final a) : ∃! H, H.Valid M ∧ InsSpec G D a H := by
  obtain ⟨-, -, hV, hS⟩ := insertion hG hD ha
  exact ⟨_, ⟨hV, hS⟩, fun H' h => h.2.unique hG.wf hD⟩

end Graph

end Tla
