import Mazurkiewicz.Mixed.Proof.Loop

/-!
# Mixed: the break of the loop and the revisit of line 23 (Must's `GetNextRev`)

Setting: Case 2 of `GetNext(c₀.G, Gt)` (`Ctx`), the loop at its break (`LoopInv` at `(c, A, X)`,
`next(c.G) = p₀`). `H := c.add p₀ none none none` (a write `co`-last) is the guard graph.

* `brk_gp` (`G_p ⊑ c.G`), `brk_pfx_H` (`c.G ⊑ H`), `brk_porf`, `brk_porf'`: the causal
  predecessors of `p₀` in `H` are in `G_p`, and every event of `G_p \ G_s` is one. `brk_porf'`
  goes through `G_p ⊑ c.G`, never through a comparison of `H` with `G_t` (the guard graph places
  `p₀` `co`-last, which need not agree with `G_t`; `porf` ignores `co`).
* `brk_delHyp`, `brk_base_eq`, `brk_delList_eq` (from `Complete.lean`'s `LoopInv.delHyp`).
* `revGuard` (by `revCond_iff_replay_step`).
* `revTarget` `G_n = G_t|(G_p.E ∪ {p₀, r₀})`, `Pfx G_n G_t`, `G_s ⊏ G_n`.
* `revisit_graphS` / `revisit_graphW`: the revisit successor's graph is `G_n` (for a write, at the
  position `wp` that agrees with `G_t`, `PosAgree`; `exists_posAgree`).
* `revisit_order`, `stepX_revisitS`, `stepX_revisitW`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : ModelX Q} {P : Program Q} {tie : Tie Q} {next : Graph Q → Option (Ev Q)}
  {pend : Graph Q → Ev Q → Prop} {J : Config Q → Prop}

namespace LoopInvN

variable {c₀ c : Config Q} {Gt X : Graph Q} {r₀ p₀ : Ev Q} {A : List (Ev Q)}

/-- `G_p ⊑ G` at the break. -/
theorem brk_gp (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) :
    Pfx M P (prefixExt c₀.G Gt p₀) c.G := by
  rw [hI.eq_of_brk hS hT hx hn]
  exact hI.gp_pfx hT hx

theorem brk_idx (hS : SchedSel M P pend next) (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X)
    (hn : next c.G = some p₀) : p₀.idx = c.G.cnt p₀.tid := (hS.nextEv_of_next hn).2

/-- `H` is well-formed, and `G ⊑ H = G + p₀` (through the structural invariant of the guard
graph; `H` need not be consistent). -/
theorem brk_wf_H (hS : SchedSel M P pend next) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) :
    (c.add p₀ none none none).G.Wf :=
  (guard_invS hI.inv (hS.nextEv_of_next hn).1 hx.prod).1.wf

theorem brk_pfx_H (hS : SchedSel M P pend next) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) :
    c.G.IsPrefixOf (c.add p₀ none none none).G :=
  (guard_invS hI.inv (hS.nextEv_of_next hn).1 hx.prod).2

/-- `G_p ⊑ H`. -/
theorem brk_gp_H (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) :
    (prefixExt c₀.G Gt p₀).IsPrefixOf (c.add p₀ none none none).G :=
  (hI.brk_gp hS hT hx hn).pre.trans (hI.brk_pfx_H hS hx hn)

theorem porf_H_iff (hS : SchedSel M P pend next) (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X)
    (hn : next c.G = some p₀)
    {a b : Ev Q} (hb : b ≠ p₀) :
    (c.add p₀ none none none).G.porf a b ↔ c.G.porf a b :=
  hI.inv.wf.porf_add_iff (hI.brk_idx hS hn) (by simp) (by simp) hb

/-- A causal predecessor of `p₀` in `H` is an event of `G_p`. -/
theorem brk_porf (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) {x : Ev Q}
    (h : (c.add p₀ none none none).G.porf x p₀) : x ∈ (prefixExt c₀.G Gt p₀).events := by
  have hidx := hI.brk_idx hS hn
  have hp₀c : p₀ ∉ c.G.events := hI.np₀
  obtain ⟨b, hxb, hbs⟩ := TransGen.tail'_iff.mp h
  have hbpo : (c.add p₀ none none none).G.po b p₀ := by
    rcases hbs with h' | ⟨-, hrf⟩ | ⟨-, hm⟩
    · exact h'
    · change (c.G.add p₀ none none none).rf p₀ = _ at hrf
      simp at hrf
    · change (c.G.add p₀ none none none).mrf p₀ = _ at hm
      simp at hm
  obtain ⟨hbH, -, hbt, hbi⟩ := hbpo
  have hbp : b ≠ p₀ := by rintro rfl; exact lt_irrefl _ hbi
  have hbc : b ∈ c.G.events := by
    change b ∈ insert p₀ c.G.events at hbH
    exact (Finset.mem_insert.mp hbH).resolve_left hbp
  have hbGp := hI.thr_sub hT hx hbc hbt
  rcases reflTransGen_iff_eq_or_transGen.mp hxb with rfl | hxb'
  · exact hbGp
  · have h1 := (hI.porf_H_iff hS hn hbp).mp hxb'
    have hGpc := hI.brk_gp hS hT hx hn
    exact (Finset.mem_inter.mp ((closed_iff_porf c.G _).mp hGpc.closed h1
      (Finset.mem_inter.mpr ⟨hbc, hbGp⟩))).2

/-- Every event of `G_p \ G_s` is a causal predecessor of `p₀` in `H`. -/
theorem brk_porf' (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) {x : Ev Q}
    (hxGp : x ∈ (prefixExt c₀.G Gt p₀).events) (hxc₀ : x ∉ c₀.G.events) :
    (c.add p₀ none none none).G.porf x p₀ := by
  have hGt := hx.gt_wf
  have hGpc := hI.brk_gp hS hT hx hn
  have hidx := hI.brk_idx hS hn
  obtain ⟨-, hxs⟩ := ((mem_prefixExt hx.dom.pfx.events_subset).mp hxGp).resolve_left hxc₀
  obtain ⟨b, hxb, hbs⟩ := TransGen.tail'_iff.mp hxs
  have hbpo : Gt.po b p₀ := by
    rcases hbs with h | ⟨-, hrf⟩ | ⟨-, hm⟩
    · exact h
    · rw [hx.p₀_rf_none hGt] at hrf; cases hrf
    · rw [hx.p₀_mrf_none hGt] at hm; cases hm
  have hbGp : b ∈ (prefixExt c₀.G Gt p₀).events :=
    (mem_prefixExt hx.dom.pfx.events_subset).mpr (Or.inr ⟨hbpo.1, TransGen.single (Or.inl hbpo)⟩)
  have hbc : b ∈ c.G.events := hGpc.events_subset hbGp
  have hbp : b ≠ p₀ := fun h => hI.np₀ (h ▸ hbc)
  have hstep : (c.add p₀ none none none).G.porfStep b p₀ := by
    refine Or.inl ⟨Finset.mem_insert_of_mem hbc, Finset.mem_insert_self _ _, hbpo.2.2.1, ?_⟩
    exact hbpo.2.2.2
  rcases reflTransGen_iff_eq_or_transGen.mp hxb with rfl | hxb'
  · exact TransGen.single hstep
  · have h1 : Gt.porf x b := hxb'
    have h2 := (hx.gp_right.pre.porf_iff hbGp).mpr h1
    have h3 := hGpc.pre.porf_le h2
    exact TransGen.tail ((hI.porf_H_iff hS hn hbp).mpr h3) hstep

/-- The derived form of `brk_porf'` used by `LoopInv.delHyp`. -/
theorem brk_porf'' (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) :
    ∀ x ∈ c.G.events, x ∉ c₀.order → x ∉ A → (c.add p₀ none none none).G.porf x p₀ := by
  intro x hxc hxo hxA
  rw [hI.eq_of_brk hS hT hx hn] at hxc
  have hxGp := (hI.mem_X.mp hxc).resolve_right hxA
  exact hI.brk_porf' hS hT hx hn hxGp fun h => hxo ((hx.dom.inv.mem x).mpr h)

theorem brk_delHyp (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) :
    DelHyp c c₀.order A r₀ p₀ :=
  hI.delHyp hx (fun _ h => hI.brk_porf hS hT hx hn h) (hI.brk_porf'' hS hT hx hn)

theorem brk_del_iff (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) {x : Ev Q} :
    x ∈ (c.add p₀ none none none).del r₀ p₀ ↔ x ∈ A ∧ x ≠ r₀ :=
  (hI.brk_delHyp hS hT hx hn).del_iff hI.inv

theorem brk_base_eq (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) :
    (c.add p₀ none none none).base r₀ p₀ = (prefixExt c₀.G Gt p₀).events := by
  ext x
  exact hI.mem_base_eq hx (hI.eq_of_brk hS hT hx hn) (fun _ h => hI.brk_porf hS hT hx hn h)
    (hI.brk_porf'' hS hT hx hn)

/-- Every guard of the revisit of `r₀` by `p₀` holds in `H`. -/
theorem revGuard (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) :
    RevGuard tie (c.add p₀ none none none) r₀ p₀ := by
  have hcX := hI.eq_of_brk hS hT hx hn
  have hGpH := hI.brk_gp_H hS hT hx hn
  have hr : r₀ ∈ (c.add p₀ none none none).G.events :=
    Finset.mem_insert_of_mem (hI.sub r₀ hI.r₀_mem)
  have hnp : ¬ (c.add p₀ none none none).G.porf r₀ p₀ :=
    fun h => hx.r₀_not_mem (hI.brk_porf hS hT hx hn h)
  have hbase := hI.brk_base_eq hS hT hx hn
  have hcl : (c.add p₀ none none none).G.Closed ((c.add p₀ none none none).base r₀ p₀) := by
    rw [hbase]
    exact hGpH.closed_events
  have hrep : Replay tie P ((c.add p₀ none none none).G.restrict
      ((c.add p₀ none none none).base r₀ p₀)) (r₀ :: (c.add p₀ none none none).delList r₀ p₀)
      c.G := by
    rw [hbase, ← hGpH.eq_restrict (hI.brk_wf_H hS hx hn).supp, hI.delList_eq hx (fun _ h => hI.brk_porf hS hT hx hn h)
      (hI.brk_porf'' hS hT hx hn), hcX]
    exact hI.replay
  obtain ⟨hcond, hcs⟩ := (revCond_iff_replay_stepN hT hI.inv (hS.nextEv_of_next hn).1 hx.prod hr
    hx.cons_kind hnp).mpr ⟨hcl, hrep⟩
  refine ⟨hr, ?_, hnp, hcond, hcs⟩
  rcases hx.kind with ⟨-, hR, -, hm⟩ | ⟨-, y, h1, h2⟩
  · exact Or.inl ⟨hR, hm⟩
  · exact Or.inr ⟨y, h1, h2⟩

end LoopInvN

/-! ### The target of the revisit, `G_n = G_t|(G_p.E ∪ {p₀, r₀})` -/

/-- `G_n` (Must's `revTarget`), as a restriction of `G_t`. -/
noncomputable def revTarget (Gs Gt : Graph Q) (p₀ r₀ : Ev Q) : Graph Q :=
  Gt.restrict (insert r₀ (insert p₀ (prefixExt Gs Gt p₀).events))

namespace CtxN

variable {c₀ : Config Q} {Gt : Graph Q} {r₀ p₀ : Ev Q}

theorem src_eq (hx : CtxN M P next J c₀ Gt r₀ p₀) {a : Ev Q}
    (h : Gt.rf r₀ = some (.snd a) ∨ Gt.mrf r₀ = some (.w a)) : a = p₀ := by
  have hGt := hx.gt_wf
  rcases hx.src with hs | hs <;> rcases h with h | h
  · rw [hs] at h; cases h; rfl
  · obtain ⟨-, x, hx', -⟩ := hGt.mrf_mem _ _ h
    have := (hGt.rf_match _ _ hs).isRecv
    exact absurd this hx'.isRead.not_isRecv
  · obtain ⟨-, x, hx', -⟩ := hGt.mrf_mem _ _ hs
    have := (hGt.rf_match _ _ h).isRecv
    exact absurd this hx'.isRead.not_isRecv
  · rw [hs] at h; cases h; rfl

theorem mem_revTarget (hx : CtxN M P next J c₀ Gt r₀ p₀) {x : Ev Q} :
    x ∈ (revTarget c₀.G Gt p₀ r₀).events ↔ x = r₀ ∨ x = p₀ ∨ x ∈ (prefixExt c₀.G Gt p₀).events := by
  unfold revTarget
  rw [restrict_events, Finset.mem_inter, Finset.mem_insert, Finset.mem_insert]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rcases h with rfl | rfl | h
    · exact hx.dom.mem
    · exact hx.p₀_mem
    · exact hx.gp_right.events_subset h

/-- `G_n ⊑ G_t`. -/
theorem revTarget_pfx (hx : CtxN M P next J c₀ Gt r₀ p₀) : Pfx M P (revTarget c₀.G Gt p₀ r₀) Gt := by
  have hGt := hx.gt_wf
  have hsub := hx.dom.pfx.events_subset
  have h1 : Gt.Closed (insert p₀ (prefixExt c₀.G Gt p₀).events) := by
    refine closed_insert hGt hx.gp_right.closed fun a ha => ?_
    rw [prefixExt_events hsub]
    exact Finset.mem_union_right _ (mem_pred.mpr ⟨(hGt.mem_of_porfStep ha).1, TransGen.single ha⟩)
  have h2 : Gt.Closed (insert r₀ (insert p₀ (prefixExt c₀.G Gt p₀).events)) := by
    refine closed_insert hGt h1 fun a ha => ?_
    rcases porfStep_next hx.dom.pfx (P.idx_of_nextEv hx.nextEv) ha with h | h | h
    · exact Finset.mem_insert_of_mem (hx.gp_left.events_subset h)
    · rw [hx.src_eq (Or.inl h)]; exact Finset.mem_insert_self _ _
    · rw [hx.src_eq (Or.inr h)]; exact Finset.mem_insert_self _ _
  exact Pfx.of_isPrefixOf hx.dom.pfx.cons' hx.dom.pfx.exec' ⟨_, h2, rfl⟩

/-- `G_s ⊏ G_n`. -/
theorem revTarget_sPfx (hx : CtxN M P next J c₀ Gt r₀ p₀) : SPfx M P c₀.G (revTarget c₀.G Gt p₀ r₀) := by
  have hp := hx.revTarget_pfx
  refine sPfx_iff_exists.mpr ⟨Pfx.of_between hx.dom.pfx hp fun x h => ?_, r₀,
    hx.mem_revTarget.mpr (Or.inl rfl), hx.r₀_not_mem_c₀⟩
  exact hx.mem_revTarget.mpr (Or.inr (Or.inr (hx.gp_left.events_subset h)))

/-- The coherence lists of `G_t` filtered to a set that agrees with `G_p` on the writes of the
location are those of `G_p`. -/
theorem gt_co_filter (hx : CtxN M P next J c₀ Gt r₀ p₀) (E : Finset (Ev Q)) (y : Loc)
    (hE : ∀ z ∈ Gt.co y, (z ∈ E ↔ z ∈ (prefixExt c₀.G Gt p₀).events)) :
    (Gt.co y).filter (fun z => decide (z ∈ E)) = (prefixExt c₀.G Gt p₀).co y := by
  rw [hx.gp_right.co_eq y]
  exact List.filter_congr fun z hz => by simp [hE z hz]

end CtxN

namespace LoopInvN

variable {c₀ c : Config Q} {Gt X : Graph Q} {r₀ p₀ : Ev Q} {A : List (Ev Q)}

/-- The events of `H` kept by the revisit. -/
theorem brk_kept (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) {x : Ev Q} :
    (x ∈ (c.add p₀ none none none).G.events ∧ x ∉ (c.add p₀ none none none).del r₀ p₀) ↔
      x = r₀ ∨ x = p₀ ∨ x ∈ (prefixExt c₀.G Gt p₀).events := by
  have hcX := hI.eq_of_brk hS hT hx hn
  have hdel := fun x => hI.brk_del_iff hS hT hx hn (x := x)
  have hGpc := hI.brk_gp hS hT hx hn
  change (x ∈ insert p₀ c.G.events ∧ _) ↔ _
  rw [hdel, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hxc, hxd⟩
    · exact Or.inr (Or.inl rfl)
    · rw [hcX] at hxc
      rcases hI.mem_X.mp hxc with h | h
      · exact Or.inr (Or.inr h)
      · by_cases hxr : x = r₀
        · exact Or.inl hxr
        · exact absurd ⟨h, hxr⟩ hxd
  · rintro (rfl | rfl | h)
    · exact ⟨Or.inr (hI.sub _ hI.r₀_mem), fun h => h.2 rfl⟩
    · exact ⟨Or.inl rfl, fun h => hI.np₀ (hI.sub _ h.1)⟩
    · exact ⟨Or.inr (hGpc.events_subset h), fun hd => hI.disj x hd.1 h⟩

/-- On `G_p` the sources and outcomes of `H` are those of `G_t`. -/
theorem brk_val (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) {x : Ev Q}
    (hx' : x ∈ (prefixExt c₀.G Gt p₀).events) :
    (c.add p₀ none none none).G.rf x = Gt.rf x ∧ (c.add p₀ none none none).G.mrf x = Gt.mrf x ∧
      (c.add p₀ none none none).G.nd x = Gt.nd x := by
  have hGpc := hI.brk_gp hS hT hx hn
  have hxp : x ≠ p₀ := fun h => hx.p₀_not_mem (h ▸ hx')
  change (c.G.add p₀ none none none).rf x = _ ∧ (c.G.add p₀ none none none).mrf x = _ ∧
    (c.G.add p₀ none none none).nd x = _
  simp only [add_rf, add_mrf, add_nd, Function.update_of_ne hxp]
  exact ⟨(hGpc.rf_eq hx').symm.trans (hx.gp_right.rf_eq hx'),
    (hGpc.mrf_eq hx').symm.trans (hx.gp_right.mrf_eq hx'),
    (hGpc.nd_eq hx').symm.trans (hx.gp_right.nd_eq hx')⟩

theorem p₀_nd_none (hx : CtxN M P next J c₀ Gt r₀ p₀) {G : Graph Q} (hG : G.Wf) : G.nd p₀ = none := by
  refine hG.nd_none (Or.inr ?_)
  rcases hx.prod with h | h
  exacts [h.not_isND, h.not_isND]

/-- The coherence lists of `H` filtered to a set that agrees with `G_p` on the writes of the
location are those of `G_p`. -/
theorem brk_co_filter (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀)
    (E : Finset (Ev Q)) (y : Loc)
    (hE : ∀ z ∈ (c.add p₀ none none none).G.co y, (z ∈ E ↔ z ∈ (prefixExt c₀.G Gt p₀).events)) :
    ((c.add p₀ none none none).G.co y).filter (fun z => decide (z ∈ E)) =
      (prefixExt c₀.G Gt p₀).co y := by
  rw [(hI.brk_gp_H hS hT hx hn).co_eq (hI.brk_wf_H hS hx hn).supp y]
  exact List.filter_congr fun z hz => by simp [hE z hz]

/-- **The send revisit graph**: for a receive `r₀`, the graph of the revisit successor is
`G_n`. -/
theorem revisit_graphS (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀)
    (hrf : Gt.rf r₀ = some (.snd p₀)) :
    ((c.add p₀ none none none).revisitCfgS r₀ p₀).G = revTarget c₀.G Gt p₀ r₀ := by
  have hGt := hx.gt_wf
  have hHw : (c.add p₀ none none none).G.Wf := hI.brk_wf_H hS hx hn
  have hkept := fun x => hI.brk_kept hS hT hx hn (x := x)
  have hR : r₀.IsRecv := (hGt.rf_match _ _ hrf).isRecv
  have hpS : p₀.IsSend := (hGt.rf_match _ _ hrf).isSend
  have hrH : r₀ ∈ (c.add p₀ none none none).G.events := ((hkept r₀).mpr (Or.inl rfl)).1
  have hrp : r₀ ≠ p₀ := hx.p₀_ne_r₀.symm
  apply Graph.ext
  · ext x
    rw [mem_revisitCfgS_events, hkept, hx.mem_revTarget]
  · funext x
    simp only [revisitCfgS, setRF, Graph.remove, restrict_rf, revTarget]
    by_cases hxr : x = r₀
    · subst hxr
      simp [hrf]
    · rw [Function.update_of_ne hxr, restrict_rf]
      have hm : x ∈ (c.add p₀ none none none).G.events \ (c.add p₀ none none none).del r₀ p₀ ↔
          x ∈ insert r₀ (insert p₀ (prefixExt c₀.G Gt p₀).events) := by
        rw [Finset.mem_sdiff, hkept, Finset.mem_insert, Finset.mem_insert]
      by_cases hE : x ∈ insert r₀ (insert p₀ (prefixExt c₀.G Gt p₀).events)
      · rw [if_pos (hm.mpr hE), if_pos hE]
        rcases (Finset.mem_insert.mp hE).resolve_left hxr |> Finset.mem_insert.mp with rfl | h
        · rw [hx.p₀_rf_none hHw, hx.p₀_rf_none hGt]
        · exact (hI.brk_val hS hT hx hn h).1
      · rw [if_neg (fun h => hE (hm.mp h)), if_neg hE]
  · funext x
    simp only [revisitCfgS, setRF, Graph.remove, restrict_mrf, revTarget]
    have hm : x ∈ (c.add p₀ none none none).G.events \ (c.add p₀ none none none).del r₀ p₀ ↔
        x ∈ insert r₀ (insert p₀ (prefixExt c₀.G Gt p₀).events) := by
      rw [Finset.mem_sdiff, hkept, Finset.mem_insert, Finset.mem_insert]
    by_cases hE : x ∈ insert r₀ (insert p₀ (prefixExt c₀.G Gt p₀).events)
    · rw [if_pos (hm.mpr hE), if_pos hE]
      rcases Finset.mem_insert.mp hE with rfl | hE'
      · rw [hHw.mrf_none (Or.inr fun h => h.not_isRecv hR),
          hGt.mrf_none (Or.inr fun h => h.not_isRecv hR)]
      · rcases Finset.mem_insert.mp hE' with rfl | h
        · rw [hx.p₀_mrf_none hHw, hx.p₀_mrf_none hGt]
        · exact (hI.brk_val hS hT hx hn h).2.1
    · rw [if_neg (fun h => hE (hm.mp h)), if_neg hE]
  · funext x
    simp only [revisitCfgS, setRF, Graph.remove, restrict_nd, revTarget]
    have hm : x ∈ (c.add p₀ none none none).G.events \ (c.add p₀ none none none).del r₀ p₀ ↔
        x ∈ insert r₀ (insert p₀ (prefixExt c₀.G Gt p₀).events) := by
      rw [Finset.mem_sdiff, hkept, Finset.mem_insert, Finset.mem_insert]
    by_cases hE : x ∈ insert r₀ (insert p₀ (prefixExt c₀.G Gt p₀).events)
    · rw [if_pos (hm.mpr hE), if_pos hE]
      rcases Finset.mem_insert.mp hE with rfl | hE'
      · rw [hHw.nd_none (Or.inr hR.not_isND), hGt.nd_none (Or.inr hR.not_isND)]
      · rcases Finset.mem_insert.mp hE' with rfl | h
        · rw [p₀_nd_none hx hHw, p₀_nd_none hx hGt]
        · exact (hI.brk_val hS hT hx hn h).2.2
    · rw [if_neg (fun h => hE (hm.mp h)), if_neg hE]
  · funext y
    simp only [revisitCfgS, setRF, Graph.remove, restrict_co, revTarget]
    have hnw : ∀ {z : Ev Q}, z = r₀ ∨ z = p₀ → ¬ z.IsWriteOf y := by
      rintro z (rfl | rfl) h
      · exact h.isWrite.not_isRecv hR
      · exact h.isWrite.not_isSend hpS
    rw [hI.brk_co_filter hS hT hx hn _ y fun z hz => ?_, hx.gt_co_filter _ y fun z hz => ?_]
    · have hzw := ((hGt.co_mem y z).mp hz).2
      rw [Finset.mem_insert, Finset.mem_insert]
      constructor
      · rintro (h | h | h)
        · exact absurd hzw (hnw (Or.inl h))
        · exact absurd hzw (hnw (Or.inr h))
        · exact h
      · exact fun h => Or.inr (Or.inr h)
    · have hzw := ((hHw.co_mem y z).mp hz).2
      rw [Finset.mem_sdiff, hkept]
      constructor
      · rintro (h | h | h)
        · exact absurd hzw (hnw (Or.inl h))
        · exact absurd hzw (hnw (Or.inr h))
        · exact h
      · exact fun h => Or.inr (Or.inr h)

/-! ### The write revisit -/

theorem brk_memK' (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) {x : Ev Q} :
    x ∈ (c.add p₀ none none none).G.events \ insert p₀ ((c.add p₀ none none none).del r₀ p₀) ↔
      x = r₀ ∨ x ∈ (prefixExt c₀.G Gt p₀).events := by
  have hkept := hI.brk_kept hS hT hx hn (x := x)
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases hkept.mp ⟨h1, h3⟩ with h | h | h
    · exact Or.inl h
    · exact absurd h h2
    · exact Or.inr h
  · intro h
    have hxp : x ≠ p₀ := by
      rcases h with rfl | h
      · exact hx.p₀_ne_r₀.symm
      · exact fun e => hx.p₀_not_mem (e ▸ h)
    have := hkept.mpr (h.elim Or.inl (fun h => Or.inr (Or.inr h)))
    exact ⟨this.1, hxp, this.2⟩

theorem brk_memK (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) {x : Ev Q} :
    x ∈ (keptG (c.add p₀ none none none) r₀ p₀).events ↔
      x = r₀ ∨ x ∈ (prefixExt c₀.G Gt p₀).events := by
  rw [← hI.brk_memK' hS hT hx hn]
  simp only [keptG, Graph.remove, restrict_events, Finset.mem_inter]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨(Finset.mem_sdiff.mp h).1, h⟩

/-- The coherence lists of the kept graph are those of `G_t` restricted to its events. -/
theorem kept_co (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀)
    (hRd : r₀.IsRead) (y : Loc) :
    (keptG (c.add p₀ none none none) r₀ p₀).co y =
      (Gt.co y).filter (fun z => decide (z ∈ (keptG (c.add p₀ none none none) r₀ p₀).events)) := by
  have hGt := hx.gt_wf
  have hHw : (c.add p₀ none none none).G.Wf := hI.brk_wf_H hS hx hn
  have hnr : ∀ {z : Ev Q}, z.IsWriteOf y → z ≠ r₀ := fun hz h => hRd.not_isWrite (h ▸ hz.isWrite)
  rw [hx.gt_co_filter _ y fun z hz => ?_]
  · simp only [keptG, Graph.remove, restrict_co]
    refine hI.brk_co_filter hS hT hx hn _ y fun z hz => ?_
    rw [hI.brk_memK' hS hT hx hn]
    have := hnr ((hHw.co_mem y z).mp hz).2
    exact ⟨fun h => h.resolve_left this, Or.inr⟩
  · rw [hI.brk_memK hS hT hx hn]
    have := hnr ((hGt.co_mem y z).mp hz).2
    exact ⟨fun h => h.resolve_left this, Or.inr⟩

theorem p₀_not_mem_K (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) :
    p₀ ∉ (keptG (c.add p₀ none none none) r₀ p₀).events := by
  rw [hI.brk_memK hS hT hx hn]
  rintro (h | h)
  · exact hx.p₀_ne_r₀ h
  · exact hx.p₀_not_mem h

/-- The position of `p₀` in the kept graph that agrees with `G_t` exists. -/
theorem exists_posAgree (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀)
    (hRd : r₀.IsRead) {y : Loc} (hy : p₀.IsWriteOf y) :
    ∃ wp, PosAgree ((keptG (c.add p₀ none none none) r₀ p₀).co y) p₀ wp
      ((Gt.co y).filter (fun z => decide (z ∈ insert p₀
        (keptG (c.add p₀ none none none) r₀ p₀).events))) := by
  obtain ⟨wp, hv, heq⟩ := exists_pos_filter_insert hx.gt_wf hx.p₀_mem hy
    (hI.p₀_not_mem_K hS hT hx hn)
  have hk := hI.kept_co hS hT hx hn hRd y
  refine ⟨wp, ?_, ?_⟩
  · cases wp with
    | init => trivial
    | w p =>
      change p ∈ (Gt.restrict _).co y at hv
      rw [restrict_co] at hv
      change p ∈ _
      rw [hk]
      exact hv
  · rw [hk]
    exact heq.symm

/-- **The write revisit graph**: for a read `r₀`, with `w₀ = p₀` placed in the kept graph as in
`G_t`, the graph of the revisit successor is `G_n`. -/
theorem revisit_graphW (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀)
    (hmrf : Gt.mrf r₀ = some (.w p₀)) {y : Loc} (hy : p₀.IsWriteOf y) {wp : MSrc Q}
    (hpa : PosAgree ((keptG (c.add p₀ none none none) r₀ p₀).co y) p₀ wp
      ((Gt.co y).filter (fun z => decide (z ∈ insert p₀
        (keptG (c.add p₀ none none none) r₀ p₀).events)))) :
    ((c.add p₀ none none none).revisitCfgW r₀ p₀ wp).G = revTarget c₀.G Gt p₀ r₀ := by
  have hGt := hx.gt_wf
  have hHw : (c.add p₀ none none none).G.Wf := hI.brk_wf_H hS hx hn
  have hkept := fun x => hI.brk_kept hS hT hx hn (x := x)
  have hRd : r₀.IsRead := ((hGt.mrf_mem _ _ hmrf).2.choose_spec.1).isRead
  have hmK' := fun x => hI.brk_memK' hS hT hx hn (x := x)
  have hmK := fun x => hI.brk_memK hS hT hx hn (x := x)
  have hp₀H : p₀ ∈ (c.add p₀ none none none).G.events := Finset.mem_insert_self _ _
  have hrp : r₀ ≠ p₀ := hx.p₀_ne_r₀.symm
  have hE : ∀ x, x ≠ p₀ → (x ∈ (c.add p₀ none none none).G.events \
      insert p₀ ((c.add p₀ none none none).del r₀ p₀) ↔
      x ∈ insert r₀ (insert p₀ (prefixExt c₀.G Gt p₀).events)) := by
    intro x hxp
    rw [hmK', Finset.mem_insert, Finset.mem_insert]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl h
      · exact absurd h hxp
      · exact Or.inr h
  have hp₀E : p₀ ∈ insert r₀ (insert p₀ (prefixExt c₀.G Gt p₀).events) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hr₀E : r₀ ∈ insert r₀ (insert p₀ (prefixExt c₀.G Gt p₀).events) :=
    Finset.mem_insert_self _ _
  apply Graph.ext
  · ext x
    rw [mem_revisitCfgW_events hp₀H, hkept, hx.mem_revTarget]
  · funext x
    simp only [revisitCfgW, setMRF, Graph.addAt, Graph.remove, revTarget, restrict_rf]
    by_cases hxp : x = p₀
    · subst hxp
      rw [Function.update_self, if_pos hp₀E, hx.p₀_rf_none hGt]
    · rw [Function.update_of_ne hxp, restrict_rf]
      by_cases hxE : x ∈ insert r₀ (insert p₀ (prefixExt c₀.G Gt p₀).events)
      · rw [if_pos ((hE x hxp).mpr hxE), if_pos hxE]
        rcases Finset.mem_insert.mp hxE with rfl | h
        · rw [hHw.rf_none (Or.inr hRd.not_isRecv), hGt.rf_none (Or.inr hRd.not_isRecv)]
        · rcases Finset.mem_insert.mp h with h | h
          · exact absurd h hxp
          · exact (hI.brk_val hS hT hx hn h).1
      · rw [if_neg (fun h => hxE ((hE x hxp).mp h)), if_neg hxE]
  · funext x
    simp only [revisitCfgW, setMRF, Graph.addAt, Graph.remove, revTarget, restrict_mrf]
    by_cases hxr : x = r₀
    · subst hxr
      rw [Function.update_self, if_pos hr₀E, hmrf]
    · rw [Function.update_of_ne hxr]
      by_cases hxp : x = p₀
      · subst hxp
        rw [Function.update_self, if_pos hp₀E, hx.p₀_mrf_none hGt]
      · rw [Function.update_of_ne hxp, restrict_mrf]
        by_cases hxE : x ∈ insert r₀ (insert p₀ (prefixExt c₀.G Gt p₀).events)
        · rw [if_pos ((hE x hxp).mpr hxE), if_pos hxE]
          rcases Finset.mem_insert.mp hxE with h | h
          · exact absurd h hxr
          · rcases Finset.mem_insert.mp h with h | h
            · exact absurd h hxp
            · exact (hI.brk_val hS hT hx hn h).2.1
        · rw [if_neg (fun h => hxE ((hE x hxp).mp h)), if_neg hxE]
  · funext x
    simp only [revisitCfgW, setMRF, Graph.addAt, Graph.remove, revTarget, restrict_nd]
    by_cases hxp : x = p₀
    · subst hxp
      rw [Function.update_self, if_pos hp₀E, p₀_nd_none hx hGt]
    · rw [Function.update_of_ne hxp, restrict_nd]
      by_cases hxE : x ∈ insert r₀ (insert p₀ (prefixExt c₀.G Gt p₀).events)
      · rw [if_pos ((hE x hxp).mpr hxE), if_pos hxE]
        rcases Finset.mem_insert.mp hxE with rfl | h
        · rw [hHw.nd_none (Or.inr hRd.not_isND), hGt.nd_none (Or.inr hRd.not_isND)]
        · rcases Finset.mem_insert.mp h with h | h
          · exact absurd h hxp
          · exact (hI.brk_val hS hT hx hn h).2.2
      · rw [if_neg (fun h => hxE ((hE x hxp).mp h)), if_neg hxE]
  · funext z
    change (if p₀.IsWriteOf z then placeAfter ((keptG (c.add p₀ none none none) r₀ p₀).co z) p₀ wp
      else (keptG (c.add p₀ none none none) r₀ p₀).co z) = (Gt.co z).filter _
    split_ifs with hz
    · obtain rfl := hy.loc_eq hz
      rw [hpa.2]
      refine List.filter_congr fun w _ => ?_
      simp only [Finset.mem_insert, decide_eq_decide, hmK]
      tauto
    · rw [hI.kept_co hS hT hx hn hRd z]
      refine List.filter_congr fun w hw => ?_
      have hwp : w ≠ p₀ := fun h => hz (h ▸ ((hGt.co_mem z w).mp hw).2)
      simp only [Finset.mem_insert, decide_eq_decide, hmK]
      tauto

/-- The insertion order of the revisit successor starts with `c₀.order ++ [r₀]` (Must's
`revisit_order`; the send and write successors have the same order). -/
theorem revisit_order (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) :
    c₀.order ++ [r₀] <+: ((c.add p₀ none none none).revisitCfgS r₀ p₀).order := by
  have hdel := fun x => hI.brk_del_iff hS hT hx hn (x := x)
  obtain ⟨L, hL⟩ := hI.ord
  have hkeep : (c₀.order ++ [r₀]).filter
      (fun d => decide (d ∉ (c.add p₀ none none none).del r₀ p₀ ∧ d ≠ p₀)) = c₀.order ++ [r₀] := by
    refine List.filter_eq_self.mpr fun x hx' => ?_
    rcases List.mem_append.mp hx' with h | h
    · have hxc₀ : x ∈ c₀.G.events := (hx.dom.inv.mem x).mp h
      simp only [decide_eq_true_eq]
      exact ⟨fun hd => hI.disj x ((hdel x).mp hd).1 (hx.gp_left.events_subset hxc₀),
        fun hs => hx.nmem (hs ▸ hxc₀)⟩
    · rw [List.mem_singleton] at h
      subst h
      simp only [decide_eq_true_eq]
      exact ⟨fun hd => ((hdel x).mp hd).2 rfl, hx.p₀_ne_r₀.symm⟩
  change c₀.order ++ [r₀] <+: (c.order ++ [p₀]).filter _ ++ [p₀]
  rw [← hL, List.filter_append, List.filter_append, hkeep, List.append_assoc,
    List.append_assoc]
  exact List.prefix_append _ _

theorem revisit_orderW (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀) (wp : MSrc Q) :
    c₀.order ++ [r₀] <+: ((c.add p₀ none none none).revisitCfgW r₀ p₀ wp).order :=
  hI.revisit_order hS hT hx hn

/-- The send revisit of line 23 is an algorithmic step. -/
theorem stepX_revisitS (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀)
    (hrf : Gt.rf r₀ = some (.snd p₀)) :
    StepN M tie next c ((c.add p₀ none none none).revisitCfgS r₀ p₀) := by
  refine .revS hn (hx.gt_wf.rf_match _ _ hrf).isSend (hI.revGuard hS hT hx hn) ?_
  rw [hI.revisit_graphS hS hT hx hn hrf]
  exact hx.revTarget_pfx.cons

/-- The write revisit of line 23 is an algorithmic step. -/
theorem stepX_revisitW (hS : SchedSel M P pend next) (hT : TieQ9E M tie) (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (hn : next c.G = some p₀)
    (hmrf : Gt.mrf r₀ = some (.w p₀)) {y : Loc} (hy : p₀.IsWriteOf y) {wp : MSrc Q}
    (hpa : PosAgree ((keptG (c.add p₀ none none none) r₀ p₀).co y) p₀ wp
      ((Gt.co y).filter (fun z => decide (z ∈ insert p₀
        (keptG (c.add p₀ none none none) r₀ p₀).events)))) :
    StepN M tie next c ((c.add p₀ none none none).revisitCfgW r₀ p₀ wp) := by
  refine .revW hn hy (hI.revGuard hS hT hx hn) ?_ ?_
  · cases wp with
    | init => trivial
    | w p => exact hpa.1
  · rw [hI.revisit_graphW hS hT hx hn hmrf hy hpa]
    exact hx.revTarget_pfx.cons

end LoopInvN

end Mixed.Pf

#print axioms Mixed.Pf.LoopInvN.brk_porf
#print axioms Mixed.Pf.LoopInvN.brk_porf'
#print axioms Mixed.Pf.LoopInvN.revGuard
