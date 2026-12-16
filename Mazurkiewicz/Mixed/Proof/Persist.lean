import Mazurkiewicz.Mixed.Proof.GetNext
import Mazurkiewicz.Mixed.Proof.Prot

/-!
# Mixed: protection under steps (Lemma A.17) and frozen prefixes (Lemma A.18)

Mirrors `Must/Optimal.lean` (from `Prot.add` on) and `Must/OptimalPersist.lean`, for the four
mixed steps. The two non-revisit steps (`nr`, `nrW`) are handled as one shape (`AddLike`), the
two revisits (`revS`, `revW`) as one shape (`RevShape`: the kept events, the order, the sources
of the kept events other than `r`, and `r` reading `e`). Coherence is handled separately: every
step keeps the relative `co` order of the events present before and after it
(`StepX.co_filter`), so events present along a whole sequence keep their relative `co` order
(`StepSeq.co_filter`).

The generic list and relation lemmas (`rtg_cross`, `rtg_lift`, `idxOf_lt_iff_sublist`) are
Must's, used directly.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M M' : ModelX Q} {P : Program Q} {tie : Tie Q} {next : Graph Q → Option (Ev Q)}
  {pend : Graph Q → Ev Q → Prop}

namespace Config

/-! ### Basic facts on protection -/

/-- The kinds in a guarded revisit. -/
theorem _root_.Mixed.Pf.RevGuard.kinds (hg : RevGuard tie H r e) :
    (r.IsRecv ∨ r.IsRead) ∧ (e.IsSend ∨ e.IsWrite) ∧ r ≠ e := by
  rcases hg.target with ⟨hR, hm⟩ | ⟨x, hr, hw⟩
  · exact ⟨Or.inl hR, Or.inl hm.isSend, fun h => hm.isSend.not_isRecv (h ▸ hR)⟩
  · exact ⟨Or.inr hr.isRead, Or.inr hw.isWrite, fun h => hr.isRead.not_isWrite (h ▸ hw.isWrite)⟩


variable {c c' H : Config Q} {r e : Ev Q}

theorem BwRead.mem (hc : c.InvE M P) {y x : Ev Q} (h : c.BwRead y x) : x ∈ c.G.events := by
  rcases h.1 with ⟨-, h⟩ | ⟨-, h⟩
  · exact hc.wf.rf_mem _ _ h
  · exact (hc.wf.mrf_mem _ _ h).1

theorem Prot.mem (hc : c.InvE M P) {x : Ev Q} (h : c.Prot x) : x ∈ c.G.events := by
  obtain ⟨x', y, hxx', hy⟩ := h
  rcases hxx'.cases_head with rfl | ⟨w, hxw, -⟩
  · exact hy.mem hc
  · exact (hc.wf.mem_of_porfStep hxw).1

/-! ### Add-like successors (`nr`, `nrW`) -/

/-- `c'` adds the fresh next event `e` of `c` at the end of the order and keeps the sources and
outcomes of the other events. -/
structure AddLike (c c' : Config Q) (e : Ev Q) : Prop where
  nmem : e ∉ c.G.events
  idx : e.idx = c.G.cnt e.tid
  events : c'.G.events = insert e c.G.events
  order : c'.order = c.order ++ [e]
  src : ∀ y, y ≠ e → c'.G.rf y = c.G.rf y ∧ c'.G.mrf y = c.G.mrf y ∧ c'.G.nd y = c.G.nd y

theorem addLike_addN (hS : SchedSel M P pend next) (hc : c.InvE M P) (hn : next c.G = some e)
    (src : Option (Src Q)) (msrc : Option (MSrc Q)) (out : Option Val) :
    AddLike c (c.add e src msrc out) e := by
  have hidx := (hS.nextEv_of_next hn).2
  refine ⟨hc.wf.not_mem_of_idx_eq_cnt hidx, hidx, rfl, rfl, fun y hy => ?_⟩
  · simp only [Config.add, add_rf, add_mrf, add_nd, Function.update_of_ne hy, and_self]

theorem addLike_addAtN (hS : SchedSel M P pend next) (hc : c.InvE M P) (hn : next c.G = some e)
    (wp : MSrc Q) : AddLike c (c.addAt e wp) e := by
  have hidx := (hS.nextEv_of_next hn).2
  refine ⟨hc.wf.not_mem_of_idx_eq_cnt hidx, hidx, rfl, rfl, fun y hy => ?_⟩
  · simp only [Config.addAt, Graph.addAt, Function.update_of_ne hy, and_self]

namespace AddLike

variable (hA : AddLike c c' e)
include hA

theorem pos_old (hc : c.InvE M P) {x : Ev Q} (hx : x ∈ c.G.events) : c'.pos x = c.pos x := by
  simp only [pos, hA.order, List.idxOf_append_of_mem ((hc.mem x).mpr hx)]

theorem porfStep (hc : c.InvE M P) {a b : Ev Q} (h : c.G.porfStep a b) : c'.G.porfStep a b := by
  have hsub : ∀ {x}, x ∈ c.G.events → x ∈ c'.G.events := fun hx => by
    rw [hA.events]; exact Finset.mem_insert_of_mem hx
  rcases h with h | ⟨hb, hrf⟩ | ⟨hb, hm⟩
  · exact Or.inl ⟨hsub h.1, hsub h.2.1, h.2.2⟩
  · have hbe : b ≠ e := fun h' => hA.nmem (h' ▸ hb)
    exact Or.inr (Or.inl ⟨hsub hb, (hA.src b hbe).1.trans hrf⟩)
  · have hbe : b ≠ e := fun h' => hA.nmem (h' ▸ hb)
    exact Or.inr (Or.inr ⟨hsub hb, (hA.src b hbe).2.1.trans hm⟩)

theorem porf (hc : c.InvE M P) {a b : Ev Q} (h : c.G.porf a b) : c'.G.porf a b := by
  induction h with
  | single h => exact .single (hA.porfStep hc h)
  | tail _ h ih => exact .tail ih (hA.porfStep hc h)

/-- A step of causality into an old event comes from an old event and is one of `c`. -/
theorem porfStep_rev (hc : c.InvE M P) {u v : Ev Q} (h : c'.G.porfStep u v)
    (hv : v ∈ c.G.events) : c.G.porfStep u v := by
  have hve : v ≠ e := fun h' => hA.nmem (h' ▸ hv)
  rcases h with hpo | ⟨-, hrf⟩ | ⟨-, hm⟩
  · have hu : u ∈ c.G.events := by
      have := hpo.1
      rw [hA.events, Finset.mem_insert] at this
      rcases this with rfl | hu
      · have h1 := hc.wf.idx_lt_cnt hv
        rw [← hpo.2.2.1, ← hA.idx] at h1
        exact absurd hpo.2.2.2 (by omega)
      · exact hu
    exact Or.inl ⟨hu, hv, hpo.2.2⟩
  · exact Or.inr (Or.inl ⟨hv, (hA.src v hve).1.symm.trans hrf⟩)
  · exact Or.inr (Or.inr ⟨hv, (hA.src v hve).2.1.symm.trans hm⟩)

theorem prot (hc : c.InvE M P) {x : Ev Q} (h : c.Prot x) : c'.Prot x := by
  obtain ⟨x', y, hxx', ⟨hrd, hlt⟩⟩ := h
  have hy : y ∈ c.G.events := by rcases hrd with ⟨hy, -⟩ | ⟨hy, -⟩ <;> exact hy
  have hye : y ≠ e := fun h' => hA.nmem (h' ▸ hy)
  have hx' : x' ∈ c.G.events := BwRead.mem hc ⟨hrd, hlt⟩
  have hsub : y ∈ c'.G.events := by rw [hA.events]; exact Finset.mem_insert_of_mem hy
  refine ⟨x', y, Must.rtg_lift (fun _ => True) hxx' (fun _ _ => trivial)
    fun u v h _ _ => hA.porfStep hc h, ⟨?_, ?_⟩⟩
  · rcases hrd with ⟨-, hrf⟩ | ⟨-, hm⟩
    · exact Or.inl ⟨hsub, (hA.src y hye).1.trans hrf⟩
    · exact Or.inr ⟨hsub, (hA.src y hye).2.1.trans hm⟩
  · rw [hA.pos_old hc hy, hA.pos_old hc hx']
    exact hlt

end AddLike

/-! ### Revisit successors (`revS`, `revW`) -/

/-- The common shape of the two revisit successors of `H` (revisit of `r` by `e`). -/
structure RevShape (H : Config Q) (r e : Ev Q) (c' : Config Q) : Prop where
  mem : ∀ x, x ∈ c'.G.events ↔ x ∈ H.G.events ∧ x ∉ H.del r e
  order : c'.order = H.order.filter (fun d => decide (d ∉ H.del r e ∧ d ≠ e)) ++ [e]
  src : ∀ z ∈ c'.G.events, z ≠ r → c'.G.rf z = H.G.rf z ∧ c'.G.mrf z = H.G.mrf z
  nd : ∀ z ∈ c'.G.events, c'.G.nd z = H.G.nd z
  rd : c'.G.rfRel e r ∨ c'.G.mrfRel e r
  rsrc : ∀ u, c'.G.rfRel u r ∨ c'.G.mrfRel u r → u = e

theorem r_not_del : r ∉ H.del r e := fun h => lt_irrefl _ (mem_del.mp h).2.2.1

theorem revShapeS (hH : H.InvE M P) (hg : RevGuard tie H r e) (hS : e.IsSend) :
    RevShape H r e (H.revisitCfgS r e) := by
  have hrR : r.IsRecv := by
    rcases hg.target with ⟨h, -⟩ | ⟨x, -, hw⟩
    · exact h
    · exact absurd hS hw.isWrite.not_isSend
  have hrE : r ∈ H.G.events \ H.del r e := Finset.mem_sdiff.mpr ⟨hg.mem, r_not_del⟩
  refine ⟨fun x => mem_revisitCfgS_events, rfl, fun z hz hzr => ?_, fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨hzH, hzd⟩ := mem_revisitCfgS_events.mp hz
    have hzE : z ∈ H.G.events \ H.del r e := Finset.mem_sdiff.mpr ⟨hzH, hzd⟩
    simp only [revisitCfgS, setRF, Graph.remove, restrict_rf, restrict_mrf, hzE, ↓reduceIte,
      Function.update_of_ne hzr, and_self]
  · obtain ⟨hzH, hzd⟩ := mem_revisitCfgS_events.mp hz
    have hzE : z ∈ H.G.events \ H.del r e := Finset.mem_sdiff.mpr ⟨hzH, hzd⟩
    simp only [revisitCfgS, setRF, Graph.remove, restrict_nd, hzE, ↓reduceIte]
  · exact Or.inl ⟨mem_revisitCfgS_events.mpr ⟨hg.mem, r_not_del⟩, by simp [revisitCfgS, setRF]⟩
  · rintro u (⟨-, h⟩ | ⟨-, h⟩)
    · simp only [revisitCfgS, setRF, Function.update_self, Option.some.injEq, Src.snd.injEq] at h
      exact h.symm
    · simp only [revisitCfgS, setRF, Graph.remove, restrict_mrf, hrE, ↓reduceIte] at h
      rw [hH.wf.mrf_none (Or.inr fun h' => h'.not_isRecv hrR)] at h
      cases h

theorem revShapeW (hH : H.InvE M P) (hg : RevGuard tie H r e) {x : Loc} (hW : e.IsWriteOf x)
    (he : e ∈ H.G.events) (wp : MSrc Q) : RevShape H r e (H.revisitCfgW r e wp) := by
  have hrRd : r.IsRead := by
    rcases hg.target with ⟨-, hm⟩ | ⟨y, h, -⟩
    · exact absurd hm.isSend hW.isWrite.not_isSend
    · exact h.isRead
  have hre : r ≠ e := hg.kinds.2.2
  have hrE : r ∈ H.G.events \ insert e (H.del r e) :=
    Finset.mem_sdiff.mpr ⟨hg.mem, fun h => (Finset.mem_insert.mp h).elim hre r_not_del⟩
  have hmem := fun z => mem_revisitCfgW_events (H := H) (r := r) (e := e) (wp := wp) he (x := z)
  refine ⟨hmem, rfl, fun z hz hzr => ?_, fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨hzH, hzd⟩ := (hmem z).mp hz
    by_cases hze : z = e
    · subst hze
      simp only [revisitCfgW, setMRF, Graph.addAt, Function.update_of_ne hzr,
        Function.update_self]
      rw [hH.wf.rf_none (Or.inr hW.isWrite.not_isRecv), hH.wf.mrf_none (Or.inr hW.isWrite.not_isRead)]
      exact ⟨rfl, rfl⟩
    · have hzE : z ∈ H.G.events \ insert e (H.del r e) :=
        Finset.mem_sdiff.mpr ⟨hzH, fun h => (Finset.mem_insert.mp h).elim hze hzd⟩
      simp only [revisitCfgW, setMRF, Graph.addAt, Graph.remove, restrict_rf, restrict_mrf, hzE,
        ↓reduceIte, Function.update_of_ne hzr, Function.update_of_ne hze, and_self]
  · obtain ⟨hzH, hzd⟩ := (hmem z).mp hz
    by_cases hze : z = e
    · subst hze
      simp only [revisitCfgW, setMRF, Graph.addAt, Function.update_self]
      rw [hH.wf.nd_none (Or.inr hW.isWrite.not_isND)]
    · have hzE : z ∈ H.G.events \ insert e (H.del r e) :=
        Finset.mem_sdiff.mpr ⟨hzH, fun h => (Finset.mem_insert.mp h).elim hze hzd⟩
      simp only [revisitCfgW, setMRF, Graph.addAt, Graph.remove, restrict_nd, hzE, ↓reduceIte,
        Function.update_of_ne hze]
  · exact Or.inr ⟨(hmem r).mpr ⟨hg.mem, r_not_del⟩, by simp [revisitCfgW, setMRF]⟩
  · rintro u (⟨-, h⟩ | ⟨-, h⟩)
    · simp only [revisitCfgW, setMRF, Graph.addAt, Graph.remove, restrict_rf, hrE, ↓reduceIte,
        Function.update_of_ne hre] at h
      rw [hH.wf.rf_none (Or.inr hrRd.not_isRecv)] at h
      cases h
    · simp only [revisitCfgW, setMRF, Function.update_self, Option.some.injEq, MSrc.w.injEq] at h
      exact h.symm

namespace RevShape

variable (hR : RevShape H r e c')
include hR

theorem pos_lt_iff (hH : H.InvE M P) {a b : Ev Q} (ha : a ∈ H.G.events)
    (hb : b ∈ H.G.events) (had : a ∉ H.del r e) (hbd : b ∉ H.del r e) (hae : a ≠ e)
    (hbe : b ≠ e) : c'.pos a < c'.pos b ↔ H.pos a < H.pos b := by
  have hord := hR.order
  set f := fun d => decide (d ∉ H.del r e ∧ d ≠ e) with hf
  have hao : a ∈ H.order := (hH.mem a).mpr ha
  have hbo : b ∈ H.order := (hH.mem b).mpr hb
  have haf : a ∈ H.order.filter f := List.mem_filter.mpr ⟨hao, by simp [hf, had, hae]⟩
  have hbf : b ∈ H.order.filter f := List.mem_filter.mpr ⟨hbo, by simp [hf, hbd, hbe]⟩
  have hndf : (H.order.filter f).Nodup := hH.nodup.filter _
  simp only [pos, hord, List.idxOf_append_of_mem haf, List.idxOf_append_of_mem hbf]
  rw [Must.idxOf_lt_iff_sublist hndf haf hbf, Must.idxOf_lt_iff_sublist hH.nodup hao hbo]
  constructor
  · exact fun h => h.trans List.filter_sublist
  · intro h
    have := h.filter f
    simpa [hf, had, hae, hbd, hbe] using this

theorem pos_lt_e (hH : H.InvE M P) {a : Ev Q} (ha : a ∈ H.G.events) (had : a ∉ H.del r e)
    (hae : a ≠ e) : c'.pos a < c'.pos e := by
  have hord := hR.order
  set f := fun d => decide (d ∉ H.del r e ∧ d ≠ e) with hf
  have haf : a ∈ H.order.filter f :=
    List.mem_filter.mpr ⟨(hH.mem a).mpr ha, by simp [hf, had, hae]⟩
  have hsf : e ∉ H.order.filter f := fun h => by simpa [hf] using (List.mem_filter.mp h).2
  simp only [pos, hord, List.idxOf_append_of_mem haf, List.idxOf_append_of_notMem hsf,
    List.idxOf_cons_self, add_zero]
  exact List.idxOf_lt_length_of_mem haf

theorem bwRead (hH : H.InvE M P) (hg : RevGuard tie H r e) : c'.BwRead r e :=
  ⟨hR.rd, hR.pos_lt_e hH hg.mem r_not_del hg.kinds.2.2⟩

theorem porfStep {a b : Ev Q} (h : H.G.porfStep a b) (ha : a ∈ H.G.events)
    (hb : b ∈ H.G.events) (had : a ∉ H.del r e) (hbd : b ∉ H.del r e) (hbr : b ≠ r) :
    c'.G.porfStep a b := by
  have ha' := (hR.mem a).mpr ⟨ha, had⟩
  have hb' := (hR.mem b).mpr ⟨hb, hbd⟩
  rcases h with h | ⟨-, h⟩ | ⟨-, h⟩
  · exact Or.inl ⟨ha', hb', h.2.2⟩
  · exact Or.inr (Or.inl ⟨hb', (hR.src b hb' hbr).1.trans h⟩)
  · exact Or.inr (Or.inr ⟨hb', (hR.src b hb' hbr).2.trans h⟩)

/-- A step of causality of `c'` into a kept event other than `r` is one of `H`. -/
theorem porfStep_rev {u v : Ev Q} (h : c'.G.porfStep u v) (hvr : v ≠ r) :
    H.G.porfStep u v := by
  rcases h with hpo | ⟨hv, hrf⟩ | ⟨hv, hm⟩
  · exact Or.inl ⟨((hR.mem u).mp hpo.1).1, ((hR.mem v).mp hpo.2.1).1, hpo.2.2⟩
  · exact Or.inr (Or.inl ⟨((hR.mem v).mp hv).1, (hR.src v hv hvr).1.symm.trans hrf⟩)
  · exact Or.inr (Or.inr ⟨((hR.mem v).mp hv).1, (hR.src v hv hvr).2.symm.trans hm⟩)

end RevShape

/-- Line 22 with Q9, and the clause of a read: the source of a deleted or revisited reader `y`
is in `Previous(y)` (Must's `RevCond.src_mem_prev`). -/
theorem RevCond.src_mem_prev (hT : TieQ9E M' tie) (hH : H.InvE M P) {y x' : Ev Q}
    (h : RevCond tie H y e) (hrf : H.G.rf y = some (.snd x') ∨ H.G.mrf y = some (.w x')) :
    x' ∈ H.prev y e := by
  have hS : (H.ctx y e).Supp := by
    unfold Config.ctx Graph.remove
    exact (hH.wf.supp.restrict _).restrict _
  rcases hrf with hrf | hm
  · have hyR : y.IsRecv := (hH.wf.rf_some hrf).2
    by_cases hnb : y.IsRecvNB
    · rw [(revCond_recvNB hnb).mp h] at hrf
      cases hrf
    · have hb : y.IsRecvB := (hyR.recvB_or_recvNB).resolve_right hnb
      obtain ⟨s', hs', ht⟩ := (revCond_recvB hb).mp h
      rw [hrf] at hs'
      cases hs'
      obtain ⟨s'', hs''X, -, hid⟩ := hT.1 _ _ _ hS ht
      have hs''E := (mem_S _).mp hs''X
      have h1 := (mem_ctx.mp hs''E.1).1
      have hx'E : x' ∈ H.G.events := hH.wf.rf_mem _ _ hrf
      obtain ⟨ht', hi'⟩ := Prod.mk.inj hid
      have : s'' = x' := hH.wf.idx_inj s'' (mem_prev.mp h1).1 x' hx'E ht' hi'
      rw [← this]
      exact h1
  · have hyR : y.IsRead := (hH.wf.mrf_some hm).2
    obtain ⟨x, -, hx⟩ := (revCond_read hyR).mp h
    rw [hm, Option.some.injEq, eq_comm, maxWrite_eq_w] at hx
    obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp hx
    have hmem : x' ∈ (H.ctx y e).co x := by
      rw [hl']
      exact List.mem_append_right _ (List.mem_singleton_self _)
    exact (mem_ctx.mp (hS.2 x x' hmem)).1

/-- Protection survives a guarded revisit (Must's `Prot.revisit`, both kinds). -/
theorem Prot.revisit (hT : TieQ9E M' tie) (hH : H.InvE M P) (hg : RevGuard tie H r e)
    (hR : RevShape H r e c') (he : e ∈ H.G.events)
    (hread : ∀ r', H.G.rf r' ≠ some (.snd e) ∧ H.G.mrf r' ≠ some (.w e)) {x : Ev Q}
    (hx : H.Prot x) : x ∈ c'.G.events ∧ c'.Prot x := by
  have hkeep : ∀ z, H.Prot z → z ∈ H.G.events ∧ z ∉ H.del r e ∧ z ≠ r := fun z hz =>
    ⟨hz.mem hH, prot_not_del hH hg hread hz, fun h => not_prot_r hH hg hread (h ▸ hz)⟩
  have hek := hg.kinds.2.1
  refine ⟨(hR.mem x).mpr ⟨(hkeep x hx).1, (hkeep x hx).2.1⟩, ?_⟩
  obtain ⟨x', y, hxx', ⟨hrd, hlt⟩⟩ := hx
  have hx'E : x' ∈ H.G.events := BwRead.mem hH ⟨hrd, hlt⟩
  have hprotx' : H.Prot x' := ⟨x', y, .refl, ⟨hrd, hlt⟩⟩
  have hlift : ∀ {a b : Ev Q}, ReflTransGen H.G.porfStep a b →
      (∀ z, ReflTransGen H.G.porfStep z b → z ∈ H.G.events ∧ z ∉ H.del r e ∧ z ≠ r) →
      ReflTransGen c'.G.porfStep a b := fun h hQ =>
    Must.rtg_lift (fun z => z ∈ H.G.events ∧ z ∉ H.del r e ∧ z ≠ r) h hQ
      fun u v huv hu hv => hR.porfStep huv hu.1 hv.1 hu.2.1 hv.2.1 hv.2.2
  have hsrc : H.G.rf y = some (.snd x') ∨ H.G.mrf y = some (.w x') := by
    rcases hrd with ⟨-, h⟩ | ⟨-, h⟩
    exacts [Or.inl h, Or.inr h]
  have hyE : y ∈ H.G.events := by rcases hrd with ⟨h, -⟩ | ⟨h, -⟩ <;> exact h
  by_cases hy : y ∈ insert r (H.del r e)
  · have hmem := RevCond.src_mem_prev hT hH (hg.cond y hy) hsrc
    have hx's' : H.G.porf x' e := by
      rcases (mem_prev.mp hmem).2 with h | h
      · exact absurd h (not_le.mpr hlt)
      · exact h
    have hxs : ReflTransGen H.G.porfStep x e := hxx'.trans hx's'.to_reflTransGen
    refine ⟨e, r, hlift hxs fun z hz => ?_, hR.bwRead hH hg⟩
    rcases reflTransGen_iff_eq_or_transGen.mp hz with rfl | hz
    · exact ⟨he, fun h => (mem_del.mp h).2.1 rfl, hg.kinds.2.2.symm⟩
    · refine ⟨(hH.wf.mem_of_porf hz).1, fun h => (mem_del.mp h).2.2.2 hz, ?_⟩
      rintro rfl
      exact hg.nporf hz
  · have hyr : y ≠ r := fun h => hy (h ▸ Finset.mem_insert_self _ _)
    have hyd : y ∉ H.del r e := fun h => hy (Finset.mem_insert_of_mem h)
    have hye : y ≠ e := by
      rintro rfl
      rcases hsrc with h | h
      · exact hek.elim (fun h' => h'.not_isRecv (hH.wf.rf_some h).2)
          (fun h' => h'.not_isRecv (hH.wf.rf_some h).2)
      · exact hek.elim (fun h' => (hH.wf.mrf_some h).2.not_isSend h')
          (fun h' => h'.not_isRead (hH.wf.mrf_some h).2)
    have hx'e : x' ≠ e := by
      rintro rfl
      rcases hsrc with h | h
      · exact (hread y).1 h
      · exact (hread y).2 h
    have hy' := (hR.mem y).mpr ⟨hyE, hyd⟩
    refine ⟨x', y, hlift hxx' fun z hz => hkeep z ⟨x', y, hz, ⟨hrd, hlt⟩⟩, ⟨?_, ?_⟩⟩
    · rcases hrd with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl ⟨hy', (hR.src y hy' hyr).1.trans h⟩
      · exact Or.inr ⟨hy', (hR.src y hy' hyr).2.trans h⟩
    · exact (hR.pos_lt_iff hH hyE hx'E hyd (hkeep x' hprotx').2.1 hye hx'e).mpr hlt

/-- A `porf` path into the revisiting event survives the revisit. -/
theorem porf_revisit_to_e (hH : H.InvE M P) (hg : RevGuard tie H r e) (hR : RevShape H r e c')
    (he : e ∈ H.G.events) {a : Ev Q} (hae : H.G.porf a e) : c'.G.porf a e := by
  have hQ : ∀ z, ReflTransGen H.G.porfStep z e → z ∈ H.G.events ∧ z ∉ H.del r e ∧ z ≠ r :=
    fun z hz => by
      rcases reflTransGen_iff_eq_or_transGen.mp hz with rfl | hz
      · exact ⟨he, fun h => (mem_del.mp h).2.1 rfl, hg.kinds.2.2.symm⟩
      · refine ⟨(hH.wf.mem_of_porf hz).1, fun h => (mem_del.mp h).2.2.2 hz, ?_⟩
        rintro rfl
        exact hg.nporf hz
  obtain ⟨w, haw, hws⟩ := TransGen.head'_iff.mp hae
  refine TransGen.head' (hR.porfStep haw (hQ a (.head haw hws)).1 (hQ w hws).1
    (hQ a (.head haw hws)).2.1 (hQ w hws).2.1 (hQ w hws).2.2) ?_
  exact Must.rtg_lift (fun z => z ∈ H.G.events ∧ z ∉ H.del r e ∧ z ≠ r) hws hQ
    fun u v huv hu hv => hR.porfStep huv hu.1 hv.1 hu.2.1 hv.2.1 hv.2.2

/-- `porf` paths into a protected event survive a guarded revisit. -/
theorem porf_revisit_of_prot (hH : H.InvE M P) (hg : RevGuard tie H r e)
    (hR : RevShape H r e c')
    (hread : ∀ r', H.G.rf r' ≠ some (.snd e) ∧ H.G.mrf r' ≠ some (.w e)) {a b : Ev Q}
    (hb : H.Prot b) (hab : H.G.porf a b) : c'.G.porf a b := by
  obtain ⟨x', y, hbx', hy⟩ := hb
  have hQ : ∀ z, ReflTransGen H.G.porfStep z b → z ∈ H.G.events ∧ z ∉ H.del r e ∧ z ≠ r :=
    fun z hz => by
      have hp : H.Prot z := ⟨x', y, hz.trans hbx', hy⟩
      exact ⟨hp.mem hH, prot_not_del hH hg hread hp, fun h => not_prot_r hH hg hread (h ▸ hp)⟩
  obtain ⟨w, haw, hwb⟩ := TransGen.head'_iff.mp hab
  refine TransGen.head' (hR.porfStep haw (hQ a (.head haw hwb)).1 (hQ w hwb).1
    (hQ a (.head haw hwb)).2.1 (hQ w hwb).2.1 (hQ w hwb).2.2) ?_
  exact Must.rtg_lift (fun z => z ∈ H.G.events ∧ z ∉ H.del r e ∧ z ≠ r) hwb hQ
    fun u v huv hu hv => hR.porfStep huv hu.1 hv.1 hu.2.1 hv.2.1 hv.2.2

end Config

open Config

/-! ### The two shapes of a step -/

/-- Every algorithmic step is add-like, or a guarded revisit of the shape `RevShape` from
`H = c + e` (Must's case split of `StepM`). -/
theorem StepN.shape (hS : SchedSel M P pend next) {c c' : Config Q} (h : StepN M tie next c c')
    (hc : c.InvE M P) :
    ∃ e, next c.G = some e ∧ (AddLike c c' e ∨
      ∃ r, AddLike c (c.add e none none none) e ∧ (c.add e none none none).Inv Model.wfM P ∧
        RevGuard tie (c.add e none none none) r e ∧ RevShape (c.add e none none none) r e c' ∧
        e ∈ (c.add e none none none).G.events ∧
        (∀ r', (c.add e none none none).G.rf r' ≠ some (.snd e) ∧
          (c.add e none none none).G.mrf r' ≠ some (.w e)) ∧
        (∀ x ∈ (c.add e none none none).G.events, x ≠ e →
          (c.add e none none none).pos x < (c.add e none none none).pos e)) := by
  cases h with
  | @nr e src msrc out h => exact ⟨e, h.1, Or.inl (addLike_addN hS hc h.1 src msrc out)⟩
  | @nrW e x wp hn hx _ _ => exact ⟨e, hn, Or.inl (addLike_addAtN hS hc hn wp)⟩
  | @revS e r hn hS' hg hcons =>
    have ht := (hS.nextEv_of_next hn).1
    have hH := invS_iff.mp (guard_invS hc ht (Or.inl hS')).1
    obtain ⟨h1, h2, h3⟩ := add_facts hc ht
    exact ⟨e, hn, Or.inr ⟨r, addLike_addN hS hc hn none none none, hH, hg, revShapeS hH hg hS', h1,
      h2, h3⟩⟩
  | @revW e r x wp hn hx hg _ hcons =>
    have ht := (hS.nextEv_of_next hn).1
    have hH := invS_iff.mp (guard_invS hc ht (Or.inr hx.isWrite)).1
    obtain ⟨h1, h2, h3⟩ := add_facts hc ht
    exact ⟨e, hn, Or.inr ⟨r, addLike_addN hS hc hn none none none, hH, hg,
      revShapeW hH hg hx h1 wp, h1, h2, h3⟩⟩

variable {c c' : Config Q}

/-- Protection is preserved by every step, and a protected event stays (Must's `StepM.prot`). -/
theorem StepN.prot (hS : SchedSel M P pend next) (hT : TieQ9E M' tie) (h : StepN M tie next c c') (hc : c.InvE M P) {x : Ev Q}
    (hx : c.Prot x) : x ∈ c'.G.events ∧ c'.Prot x := by
  obtain ⟨e, -, hA | ⟨r, hA, hH, hg, hR, he, hread, -⟩⟩ := h.shape hS hc
  · refine ⟨?_, hA.prot hc hx⟩
    rw [hA.events]
    exact Finset.mem_insert_of_mem (hx.mem hc)
  · exact Prot.revisit hT hH hg hR he hread (hA.prot hc hx)

/-- A protected event is not deleted by a revisit step. -/
theorem prot_not_del_step {e r x : Ev Q} (hc : c.InvE M P) (hA : AddLike c (c.add e none none none) e)
    (hH : (c.add e none none none).InvE M P) (hg : RevGuard tie (c.add e none none none) r e)
    (hread : ∀ r', (c.add e none none none).G.rf r' ≠ some (.snd e) ∧
      (c.add e none none none).G.mrf r' ≠ some (.w e)) (hx : c.Prot x) :
    x ∉ (c.add e none none none).del r e :=
  prot_not_del hH hg hread (hA.prot hc hx)

/-- `porf` paths into a protected event survive every step. -/
theorem StepN.porf_of_prot (hS : SchedSel M P pend next) (h : StepN M tie next c c') (hc : c.InvE M P) {a b : Ev Q}
    (hb : c.Prot b) (hab : c.G.porf a b) : c'.G.porf a b := by
  obtain ⟨e, -, hA | ⟨r, hA, hH, hg, hR, -, hread, -⟩⟩ := h.shape hS hc
  · exact hA.porf hc hab
  · exact porf_revisit_of_prot hH hg hR hread (hA.prot hc hb) (hA.porf hc hab)

/-- Along a sequence of steps a protected event stays protected and in the graph (Must's
`StepSeq.prot`). -/
theorem StepSeqN.prot (hS : SchedSel M P pend next) (hT : TieQ9E M' tie) {S : List (Config Q)}
    {d : Config Q} (h : StepSeqN M tie next c S d) (hc : c.InvE M P) {x : Ev Q} (hx : c.Prot x) :
    (∀ d' ∈ S, x ∈ d'.G.events ∧ d'.Prot x) ∧ x ∈ d.G.events ∧ d.Prot x := by
  induction h with
  | nil c => exact ⟨fun _ h => absurd h List.not_mem_nil, hx.mem hc, hx⟩
  | cons hs _ ih =>
    obtain ⟨h1, h2⟩ := StepN.prot hS hT hs hc hx
    obtain ⟨ih1, ih2⟩ := ih (StepN.invE hS hs hc) h2
    refine ⟨fun d' hd' => ?_, ih2⟩
    rcases List.mem_cons.mp hd' with rfl | hd'
    · exact ⟨h1, h2⟩
    · exact ih1 d' hd'

/-! ### Coherence along steps -/

theorem placeAfter_filter {l : List (Ev Q)} {e : Ev Q} {wp : MSrc Q} {p : Ev Q → Bool}
    (hp : p e = false) : (placeAfter l e wp).filter p = l.filter p := by
  cases wp with
  | init => simp [placeAfter, List.filter_cons, hp]
  | w q => exact List.filter_insertAfter_of_neg hp

/-- Every step keeps the relative `co` order of the events present before and after it. -/
theorem StepN.co_filter (hS : SchedSel M P pend next) (h : StepN M tie next c c') (hc : c.InvE M P) (l : Loc) :
    (c'.G.co l).filter (fun z => decide (z ∈ c.G.events)) =
      (c.G.co l).filter (fun z => decide (z ∈ c'.G.events)) := by
  have hco : ∀ z ∈ c.G.co l, z ∈ c.G.events := fun z hz => hc.wf.co_sub hz
  cases h with
  | @nr e src msrc out hnr =>
    have hA := addLike_addN hS hc hnr.1 src msrc out
    have hnw : ¬ e.IsWriteOf l := by
      intro hw
      rcases hnr.2 with ⟨v, hN, -⟩ | ⟨hR, -⟩ | ⟨x, hx, -⟩ | ⟨hS, -⟩ | ⟨hL, -⟩
      · exact hw.isWrite.not_isND hN
      · exact hw.isWrite.not_isRecv hR
      · exact hx.not_isWrite hw.isWrite
      · exact hw.isWrite.not_isSend hS
      · exact hw.isWrite.not_isLoc hL
    change ((c.G.add e src msrc out).co l).filter _ = (c.G.co l).filter _
    rw [add_co, if_neg hnw, List.filter_eq_self.mpr fun z hz => by simp [hco z hz],
      List.filter_eq_self.mpr fun z hz => by simp [Config.add, hco z hz]]
  | @nrW e x wp hn hx _ _ =>
    have hA := addLike_addAtN hS hc hn wp
    change (if e.IsWriteOf l then placeAfter (c.G.co l) e wp else c.G.co l).filter _ =
      (c.G.co l).filter (fun z => decide (z ∈ insert e c.G.events))
    have hr : (c.G.co l).filter (fun z => decide (z ∈ insert e c.G.events)) = c.G.co l :=
      List.filter_eq_self.mpr fun z hz => by simp [hco z hz]
    rw [hr]
    split_ifs
    · rw [placeAfter_filter (by simp [hA.nmem])]
      exact List.filter_eq_self.mpr fun z hz => by simp [hco z hz]
    · exact List.filter_eq_self.mpr fun z hz => by simp [hco z hz]
  | @revS e r hn hS' hg hcons =>
    have hA := addLike_addN hS hc hn none none none
    have hnw : ¬ e.IsWriteOf l := fun hw => hw.isWrite.not_isSend hS'
    change (((c.G.add e none none none).remove _).co l).filter _ =
      (c.G.co l).filter (fun z => decide (z ∈ ((c.G.add e none none none).remove _).events))
    simp only [Graph.remove, restrict_co, restrict_events, add_co, if_neg hnw, List.filter_filter]
    refine List.filter_congr fun z hz => ?_
    simp [hco z hz]
  | @revW e r x wp hn hx hg _ hcons =>
    have hA := addLike_addN hS hc hn none none none
    set H := c.add e none none none with hHdef
    have heK : e ∉ (H.G.remove (insert e (H.del r e))).events := by
      simp [Graph.remove]
    change ((((H.G.remove (insert e (H.del r e))).addAt e wp)).co l).filter _ =
      (c.G.co l).filter (fun z => decide (z ∈ insert e (H.G.remove (insert e (H.del r e))).events))
    have hHco : H.G.co l = if e.IsWriteOf l then c.G.co l ++ [e] else c.G.co l :=
      add_co _ _ _ _ _ l
    have hKco : (H.G.remove (insert e (H.del r e))).co l =
        (c.G.co l).filter (fun z => decide (z ∈ (H.G.remove (insert e (H.del r e))).events)) := by
      simp only [Graph.remove, restrict_co, restrict_events, hHco]
      have hcong : (c.G.co l).filter (fun z => decide (z ∈ H.G.events \ insert e (H.del r e))) =
          (c.G.co l).filter (fun z => decide (z ∈ H.G.events ∩
            (H.G.events \ insert e (H.del r e)))) :=
        List.filter_congr fun z _ => by
          simp only [Finset.mem_inter, Finset.mem_sdiff, decide_eq_decide]
          tauto
      split_ifs
      · rw [List.filter_append, hcong]
        simp
      · exact hcong
    have hfin : (c.G.co l).filter (fun z => decide (z ∈ insert e
          (H.G.remove (insert e (H.del r e))).events)) =
        (c.G.co l).filter (fun z => decide (z ∈ (H.G.remove (insert e (H.del r e))).events)) :=
      List.filter_congr fun z hz => by
        have hze : z ≠ e := fun h' => hA.nmem (h' ▸ hco z hz)
        simp [hze]
    rw [hfin]
    simp only [Graph.addAt]
    split_ifs
    · rw [placeAfter_filter (by simp [hA.nmem]), hKco, List.filter_filter]
      refine List.filter_congr fun z hz => ?_
      simp [hco z hz]
    · rw [hKco, List.filter_filter]
      refine List.filter_congr fun z hz => ?_
      simp [hco z hz]

/-- Events present along a whole sequence of steps keep their relative `co` order. -/
theorem StepSeqN.co_filter (hS : SchedSel M P pend next) {S : List (Config Q)} {d : Config Q}
    (h : StepSeqN M tie next c S d)
    (hc : c.InvE M P) {E : Finset (Ev Q)} (hE : E ⊆ c.G.events)
    (hES : ∀ d' ∈ S, E ⊆ d'.G.events) (l : Loc) :
    (d.G.co l).filter (fun z => decide (z ∈ E)) = (c.G.co l).filter (fun z => decide (z ∈ E)) := by
  induction h with
  | nil => rfl
  | @cons a b d' S' hs _ ih =>
    have hEb : E ⊆ b.G.events := hES b (List.mem_cons_self ..)
    rw [ih (StepN.invE hS hs hc) hEb (fun d'' hd'' => hES d'' (List.mem_cons_of_mem _ hd''))]
    have h1 : (b.G.co l).filter (fun z => decide (z ∈ E)) =
        ((b.G.co l).filter (fun z => decide (z ∈ a.G.events))).filter
          (fun z => decide (z ∈ E)) := by
      rw [List.filter_filter]
      exact List.filter_congr fun z _ => by
        by_cases hz : z ∈ E
        · simp [hz, hE hz]
        · simp [hz]
    have h2 : (a.G.co l).filter (fun z => decide (z ∈ E)) =
        ((a.G.co l).filter (fun z => decide (z ∈ b.G.events))).filter
          (fun z => decide (z ∈ E)) := by
      rw [List.filter_filter]
      exact List.filter_congr fun z _ => by
        by_cases hz : z ∈ E
        · simp [hz, hEb hz]
        · simp [hz]
    rw [h1, h2, StepN.co_filter hS hs hc l]

/-! ### The instance for a model -/

section Model

variable {M : Model Q} {P : Program Q} {tie : Tie Q} {c c' : Config Q} {e : Ev Q}

theorem addLike_add (hc : c.Inv M P) (hn : M.nextP P c.G = some e) (src : Option (Src Q))
    (msrc : Option (MSrc Q)) (out : Option Val) : AddLike c (c.add e src msrc out) e :=
  addLike_addN (schedSel_nextP M.toModelX P) hc hn src msrc out

theorem addLike_addAt (hc : c.Inv M P) (hn : M.nextP P c.G = some e) (wp : MSrc Q) :
    AddLike c (c.addAt e wp) e :=
  addLike_addAtN (schedSel_nextP M.toModelX P) hc hn wp

/-- Every algorithmic step is add-like, or a guarded revisit of the shape `RevShape` from
`H = c + e` (Must's case split of `StepM`). -/
theorem StepX.shape {c c' : Config Q} (h : StepX M tie P c c') (hc : c.Inv M P) :
    ∃ e, M.nextP P c.G = some e ∧ (AddLike c c' e ∨
      ∃ r, AddLike c (c.add e none none none) e ∧ (c.add e none none none).Inv M P ∧
        RevGuard tie (c.add e none none none) r e ∧ RevShape (c.add e none none none) r e c' ∧
        e ∈ (c.add e none none none).G.events ∧
        (∀ r', (c.add e none none none).G.rf r' ≠ some (.snd e) ∧
          (c.add e none none none).G.mrf r' ≠ some (.w e)) ∧
        (∀ x ∈ (c.add e none none none).G.events, x ≠ e →
          (c.add e none none none).pos x < (c.add e none none none).pos e)) := by
  cases h with
  | @nr e src msrc out h => exact ⟨e, h.1, Or.inl (addLike_add hc h.1 src msrc out)⟩
  | @nrW e x wp hn hx _ _ => exact ⟨e, hn, Or.inl (addLike_addAt hc hn wp)⟩
  | @revS e r hn hS hg hcons =>
    obtain ⟨t, ht⟩ := Model.exists_nextEv_of_nextP hn
    have hH := hc.add ht (M.ext_send _ _ hc.cons (P.idx_of_nextEv ht) hS)
    obtain ⟨h1, h2, h3⟩ := add_facts hc ht
    exact ⟨e, hn, Or.inr ⟨r, addLike_add hc hn none none none, hH, hg, revShapeS hH hg hS, h1,
      h2, h3⟩⟩
  | @revW e r x wp hn hx hg _ hcons =>
    obtain ⟨t, ht⟩ := Model.exists_nextEv_of_nextP hn
    have hH := hc.add ht (M.ext_write _ _ _ hc.cons (P.idx_of_nextEv ht) hx)
    obtain ⟨h1, h2, h3⟩ := add_facts hc ht
    exact ⟨e, hn, Or.inr ⟨r, addLike_add hc hn none none none, hH, hg,
      revShapeW hH hg hx h1 wp, h1, h2, h3⟩⟩

theorem StepX.prot (hT : TieQ9 M tie) (h : StepX M tie P c c') (hc : c.Inv M P) {x : Ev Q}
    (hx : c.Prot x) : x ∈ c'.G.events ∧ c'.Prot x :=
  StepN.prot (schedSel_nextP M.toModelX P) hT h hc hx

theorem StepX.porf_of_prot (h : StepX M tie P c c') (hc : c.Inv M P) {a b : Ev Q}
    (hb : c.Prot b) (hab : c.G.porf a b) : c'.G.porf a b :=
  StepN.porf_of_prot (schedSel_nextP M.toModelX P) h hc hb hab

theorem StepSeq.prot (hT : TieQ9 M tie) {S : List (Config Q)} {d : Config Q}
    (h : StepSeq M tie P c S d) (hc : c.Inv M P) {x : Ev Q} (hx : c.Prot x) :
    (∀ d' ∈ S, x ∈ d'.G.events ∧ d'.Prot x) ∧ x ∈ d.G.events ∧ d.Prot x :=
  StepSeqN.prot (schedSel_nextP M.toModelX P) hT h hc hx

theorem StepX.co_filter (h : StepX M tie P c c') (hc : c.Inv M P) (l : Loc) :
    (c'.G.co l).filter (fun z => decide (z ∈ c.G.events)) =
      (c.G.co l).filter (fun z => decide (z ∈ c'.G.events)) :=
  StepN.co_filter (schedSel_nextP M.toModelX P) h hc l

theorem StepSeq.co_filter {S : List (Config Q)} {d : Config Q} (h : StepSeq M tie P c S d)
    (hc : c.Inv M P) {E : Finset (Ev Q)} (hE : E ⊆ c.G.events)
    (hES : ∀ d' ∈ S, E ⊆ d'.G.events) (l : Loc) :
    (d.G.co l).filter (fun z => decide (z ∈ E)) = (c.G.co l).filter (fun z => decide (z ∈ E)) :=
  StepSeqN.co_filter (schedSel_nextP M.toModelX P) h hc hE hES l

end Model

end Mixed.Pf

#print axioms Mixed.Pf.Config.Prot.revisit
#print axioms Mixed.Pf.StepX.prot
#print axioms Mixed.Pf.StepSeq.prot
#print axioms Mixed.Pf.StepX.co_filter
#print axioms Mixed.Pf.StepSeq.co_filter
