import Mazurkiewicz.Mixed.Proof.Step

/-!
# Mixed: preservation of the configuration invariant, `ReachX.sound`

Mirrors `Must/AlgInv.lean` (`Inv.revisit`, `StepM.inv`, `inv_init`) and `Must/AlgSound.lean`
(`ReachM.sound`, `reported_mem_sem`). Every result holds for every model `M` and tie `tie`.

* `Program.exec_congr`: `Exec` reads only the events and the sources and outcomes, not `co`.
* `Config.InvE.of_add_like`: the order fields of `InvE.add` for any graph with the events of the
  addition (used for `add` and `addAt`).
* `Config.InvE.addAt` (the non-revisit write step `nrW`).
* `Config.InvE.revisitS`, `Config.InvE.revisitW` (Must's `Inv.revisit`; the send revisit and the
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
variable {M : ModelX Q} {P : Program Q} {tie : Tie Q}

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

/-- The order fields of `InvE.add`, for every graph with the events of the addition. -/
theorem InvE.of_add_like (hc : c.InvE M P) {t : Tid} {e : Ev Q} (hn : P.nextEv c.G t = some e)
    {c' : Config Q} (hord : c'.order = c.order ++ [e]) (hev : c'.G.events = insert e c.G.events)
    (hE : P.Exec c'.G) (hcons : M.cons c'.G) : c'.InvE M P := by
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
theorem InvE.addAt (hc : c.InvE M P) {t : Tid} {e : Ev Q} (hn : P.nextEv c.G t = some e)
    {wp : MSrc Q} (hcons : M.cons (c.G.addAt e wp)) : (c.addAt e wp).InvE M P :=
  hc.of_add_like hn rfl rfl
    ((Program.exec_congr rfl rfl rfl rfl).mp (Program.exec_add hc.exec hc.wf hn none none none))
    hcons

/-- The revisiting event is `po`-maximal in `H` when it is last in the order. -/
theorem InvE.po_max (hH : H.InvE M P) (hlast : ∀ x ∈ H.G.events, x ≠ e → H.pos x < H.pos e) :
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
theorem InvE.revisit_order (hH : H.InvE M P) (he : e ∈ H.G.events) (hmax : ∀ a, ¬ H.G.po e a)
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
theorem InvE.revisitS (hH : H.InvE M P) (he : e ∈ H.G.events)
    (hlast : ∀ x ∈ H.G.events, x ≠ e → H.pos x < H.pos e) (hnp : ¬ H.G.porf r e)
    (hcons : M.cons (H.revisitCfgS r e).G) : (H.revisitCfgS r e).InvE M P := by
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
theorem InvE.revisitW (hH : H.InvE M P) (he : e ∈ H.G.events)
    (hlast : ∀ x ∈ H.G.events, x ≠ e → H.pos x < H.pos e) (hnp : ¬ H.G.porf r e) {wp : MSrc Q}
    (hcons : M.cons (H.revisitCfgW r e wp).G) : (H.revisitCfgW r e wp).InvE M P := by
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
theorem inv_init : (init : Config Q).InvE M P where
  nodup := List.nodup_nil
  mem := by simp [init, Graph.empty]
  po := List.Pairwise.nil
  wf := Graph.empty_wf
  exec := by simp [Program.Exec, init, Graph.empty]
  cons := M.empty

end Config

open Config

/-! ### A fresh addition is a prefix step -/

theorem Graph.Supp.add {G : Graph Q} (hG : G.Supp) (e : Ev Q) (src : Option (Src Q))
    (msrc : Option (MSrc Q)) (out : Option Val) : (G.add e src msrc out).Supp := by
  refine ⟨fun x hx => ?_, fun y x hx => ?_⟩
  · simp only [add_events, Finset.mem_insert, not_or] at hx
    simp only [add_rf, add_mrf, add_nd, Function.update_of_ne hx.1]
    exact hG.1 x hx.2
  · rw [add_co] at hx
    split_ifs at hx
    · rcases List.mem_append.mp hx with h | h
      · exact Finset.mem_insert_of_mem (hG.2 y x h)
      · rw [List.mem_singleton] at h; subst h; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (hG.2 y x hx)

/-- `G ⊑ G + e` for a fresh `e` with its sources in `G`. -/
theorem Graph.Wf.isPrefixOf_add {G : Graph Q} (hG : G.Wf) {e : Ev Q}
    (hidx : e.idx = G.cnt e.tid) {src : Option (Src Q)} {msrc : Option (MSrc Q)}
    {out : Option Val} :
    G.IsPrefixOf (G.add e src msrc out) := by
  have he := hG.not_mem_of_idx_eq_cnt hidx
  refine ⟨G.events, fun a b hab hb => ?_, ?_⟩
  · have hb := Finset.mem_inter.mp (Finset.mem_coe.mp hb)
    have hbe : b ≠ e := fun h => he (h ▸ hb.2)
    rcases hG.porfStep_add_cases hidx hab with h | h
    · have ha := (hG.mem_of_porfStep h).1
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem ha, ha⟩)
    · exact absurd h hbe
  · have h := (hG.remove_add hidx (src := src) (msrc := msrc) (out := out)).symm
    refine h.trans ((hG.supp.add e src msrc out).restrict_congr fun x _ => ?_)
    simp only [add_events, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro h1
      exact ⟨Or.inr h1, fun h2 => he (h2 ▸ h1)⟩

/-! ### The structural model -/

/-- Adding a fresh event without sources or outcome to a well-formed graph, for an event that
is not a receive, a read or an ND event. -/
theorem Graph.Wf.add_none {G : Graph Q} (hG : G.Wf) {e : Ev Q} (hidx : e.idx = G.cnt e.tid)
    (hR : ¬ e.IsRecv) (hRd : ¬ e.IsRead) (hN : ¬ e.IsND) : (G.add e none none none).Wf :=
  hG.add hidx (by simpa using hR) (by simp) (by simp) (by simpa using hRd) (by simp)
    (by simpa using hN) (by simp)

/-- The structural model: consistency is well-formedness (every clause holds by `Wf.add` and
`Wf.restrict`). -/
def Model.wfM : Model Q where
  cons G := G.Wf
  wf _ h := h
  empty := Graph.empty_wf
  prefixClosed G E (hG : G.Wf) hE := hG.restrict hE
  ext_send G e (hG : G.Wf) hidx hS := hG.add_none hidx hS.not_isRecv
    (fun h => h.not_isSend hS) hS.not_isND
  ext_loc G e (hG : G.Wf) hidx hL := hG.add_none hidx hL.not_isRecv
    (fun h => h.not_isLoc hL) hL.not_isND
  ext_nd G e v (hG : G.Wf) hidx hN hv := hG.add hidx (by simpa using hN.not_isRecv) (by simp)
    (by simp) (by simpa using fun h => Ev.IsRead.not_isND h hN) (by simp) (by simp [hN])
    (by simp [hv])
  ext_bot G e (hG : G.Wf) hidx hNB := hG.add hidx (by simp [hNB.isRecv]) (fun _ => hNB) (by simp)
    (by simpa using fun h => Ev.IsRead.not_isRecv h hNB.isRecv) (by simp)
    (by simpa using hNB.isRecv.not_isND) (by simp)
  ext_recvB G e (hG : G.Wf) hidx hB := by
    by_cases hex : ∃ s ∈ G.US, s.Matches e
    · obtain ⟨s, hs, hm⟩ := hex
      refine Or.inl ⟨s, (G.mem_S).mpr ⟨((G.mem_US).mp hs).1, ((G.mem_US).mp hs).2.1⟩, ?_⟩
      exact hG.add hidx (by simp [hB.isRecv]) (by simp) (fun s' h => by cases h; exact ⟨hs, hm⟩)
        (by simpa using fun h => Ev.IsRead.not_isRecv h hB.isRecv) (by simp)
        (by simpa using hB.isRecv.not_isND) (by simp)
    · refine Or.inr fun s hs hm => ?_
      by_contra hn
      push_neg at hn
      exact hex ⟨s, (G.mem_US).mpr ⟨((G.mem_S).mp hs).1, ((G.mem_S).mp hs).2, hn⟩, hm⟩
  ext_read G e x (hG : G.Wf) hidx hx := hG.add hidx (by simpa using hx.isRead.not_isRecv) (by simp)
    (by simp) (by simp [hx.isRead])
    (fun w h => by
      rw [Option.some.injEq, maxWrite_eq_w] at h
      have hw := List.mem_of_getLast? h
      exact ⟨hG.co_sub hw, x, hx, ((hG.co_mem x w).mp hw).2⟩)
    (by simpa using hx.isRead.not_isND) (by simp)
  ext_write G e x (hG : G.Wf) hidx hx := hG.add_none hidx hx.isWrite.not_isRecv
    hx.isWrite.not_isRead hx.isWrite.not_isND

theorem Model.wfM_cons {G : Graph Q} : (Model.wfM : Model Q).cons G ↔ G.Wf := Iff.rfl

namespace Config

variable {R : Program Q} {M : ModelX Q} {c : Config Q}

/-- `InvS` is `Inv` for the structural model. -/
theorem invS_iff : c.InvS R ↔ c.Inv Model.wfM R :=
  ⟨fun h => ⟨h.nodup, h.mem, h.po, h.wf, h.exec, h.wf⟩,
    fun h => ⟨h.nodup, h.mem, h.po, h.wf, h.exec⟩⟩

theorem InvE.invS (h : c.InvE M R) : c.InvS R := ⟨h.nodup, h.mem, h.po, h.wf, h.exec⟩

theorem InvS.invE (h : c.InvS R) (hc : M.cons c.G) : c.InvE M R :=
  ⟨h.nodup, h.mem, h.po, h.wf, h.exec, hc⟩

theorem InvE.inv (h : c.InvE M R) : c.Inv Model.wfM R := invS_iff.mp h.invS

end Config

open Config

/-! ### The guard graph -/

section Guard

variable {M : ModelX Q} {R : Program Q}

/-- **The guard graph is structurally sound**: for the next event `e` of a thread of a
configuration with `InvE`, `c + e` satisfies `InvS`, and `c.G` is a prefix of it. Proved with
`InvE.add` for the structural model. -/
theorem guard_invS {c : Config Q} (hc : c.InvE M R) {t : Tid} {e : Ev Q}
    (hn : R.nextEv c.G t = some e) (hk : e.IsSend ∨ e.IsWrite) :
    (c.add e none none none).InvS R ∧ c.G.IsPrefixOf (c.add e none none none).G := by
  have hidx := R.idx_of_nextEv hn
  have hw : (c.G.add e none none none).Wf := by
    rcases hk with hS | hW
    · exact Model.wfM.ext_send _ e hc.wf hidx hS
    · obtain ⟨x, hx⟩ := hW.exists_loc
      exact Model.wfM.ext_write _ e x hc.wf hidx hx
  exact ⟨invS_iff.mpr (hc.inv.add hn hw), hc.wf.isPrefixOf_add hidx⟩

/-- `InvE.revisitS` from the structural invariant of the guard graph: a consistent send revisit
successor satisfies `InvE`. -/
theorem Config.InvS.revisitS_invE {H : Config Q} (hH : H.InvS R) {r e : Ev Q} (he : e ∈ H.G.events)
    (hlast : ∀ x ∈ H.G.events, x ≠ e → H.pos x < H.pos e) (hnp : ¬ H.G.porf r e)
    (hcons : M.cons (H.revisitCfgS r e).G) : (H.revisitCfgS r e).InvE M R :=
  (invS_iff.mpr ((invS_iff.mp hH).revisitS he hlast hnp (M.wf _ hcons))).invE hcons

/-- `InvE.revisitW` from the structural invariant of the guard graph. -/
theorem Config.InvS.revisitW_invE {H : Config Q} (hH : H.InvS R) {r e : Ev Q} (he : e ∈ H.G.events)
    (hlast : ∀ x ∈ H.G.events, x ≠ e → H.pos x < H.pos e) (hnp : ¬ H.G.porf r e) {wp : MSrc Q}
    (hcons : M.cons (H.revisitCfgW r e wp).G) : (H.revisitCfgW r e wp).InvE M R :=
  (invS_iff.mpr ((invS_iff.mp hH).revisitW he hlast hnp (M.wf _ hcons))).invE hcons

end Guard

/-- `revCond_iff_replay_step` with the guard graph used through `InvS`: for the revisit by the next
event `e` of a thread (a send, or a write placed `co`-last), the guards hold iff `K` is
`porf`-closed and the canonical replay from `H|K` of `r :: Deleted` reproduces the graph of `c`.
No consistency of the guard graph is needed. -/
theorem revCond_iff_replay_stepN {M M' : ModelX Q} {R : Program Q} {tie : Tie Q}
    (hT : TieQ9E M' tie) {c : Config Q} (hc : c.InvE M R) {t : Tid} {e r : Ev Q}
    (hn : R.nextEv c.G t = some e) (hek : e.IsSend ∨ e.IsWrite)
    (hr : r ∈ (c.add e none none none).G.events) (hrk : r.IsRecv ∨ r.IsRead)
    (hnp : ¬ (c.add e none none none).G.porf r e) :
    ((∀ d ∈ insert r ((c.add e none none none).del r e), RevCond tie (c.add e none none none) d e) ∧
        RevCond tie (c.add e none none none) e e) ↔
      (c.add e none none none).G.Closed ((c.add e none none none).base r e) ∧
        Replay tie R ((c.add e none none none).G.restrict ((c.add e none none none).base r e))
          (r :: (c.add e none none none).delList r e) c.G := by
  have hidx := R.idx_of_nextEv hn
  have hH := invS_iff.mp (guard_invS hc hn hek).1
  obtain ⟨hs, hread, hlast⟩ := add_facts hc hn
  have hrem : (c.add e none none none).G.remove {e} = c.G := hc.wf.remove_add hidx
  have hself : RevCond tie (c.add e none none none) e e := by
    rcases hek with hS | hW
    · exact revCond_self_send hS fun r' => (hread r').1
    · obtain ⟨x, hx⟩ := hW.exists_loc
      refine revCond_self_write hx hH.wf (fun r' => (hread r').2) ?_
      change ((c.G.add e none none none).co x).getLast? = some e
      rw [add_co, if_pos hx, List.getLast?_concat]
  rw [← hrem, ← revCond_iff_replay hT hH hs hek hread hlast hr hrk hnp]
  exact ⟨fun h => h.1, fun h => ⟨h, hself⟩⟩

section Sched

variable {M : ModelX Q} {R : Program Q} {tie : Tie Q} {next : Graph Q → Option (Ev Q)}
  {pend : Graph Q → Ev Q → Prop}

/-- The invariant is preserved by every step of the search for a scheduler with the selection
contract (`StepX.inv`; the guard graph of a revisit is used through `InvS` only). -/
theorem StepN.invE (hS : SchedSel M R pend next) {c c' : Config Q} (h : StepN M tie next c c')
    (hc : c.InvE M R) : c'.InvE M R := by
  cases h with
  | @nr e src msrc out h =>
    obtain ⟨hn, -⟩ := hS.nextEv_of_next h.1
    have hidx := R.idx_of_nextEv hn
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
    obtain ⟨hn, -⟩ := hS.nextEv_of_next hn
    exact (invS_iff.mpr (hc.inv.addAt hn (M.wf _ hcons))).invE hcons
  | revS hn hS' hg hcons =>
    obtain ⟨hn, -⟩ := hS.nextEv_of_next hn
    obtain ⟨hH, -⟩ := guard_invS hc hn (Or.inl hS')
    obtain ⟨h1, -, h3⟩ := add_facts hc.inv hn
    exact hH.revisitS_invE h1 h3 hg.nporf hcons
  | revW hn hx hg _ hcons =>
    obtain ⟨hn, -⟩ := hS.nextEv_of_next hn
    obtain ⟨hH, -⟩ := guard_invS hc hn (Or.inr hx.isWrite)
    obtain ⟨h1, -, h3⟩ := add_facts hc.inv hn
    exact hH.revisitW_invE h1 h3 hg.nporf hcons

end Sched

section Model

variable {M : Model Q} {P : Program Q} {tie : Tie Q}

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

end Model

end Mixed.Pf
