import Mazurkiewicz.Mixed.Proof.Replay

/-!
# Mixed: the replay base of a revisit, `base_closedX`, `revCond_iff_replayX`

Mirrors the second half of `Must/ReplayRev.lean`. Setting: `H` with `Config.Inv`, a revisiting
event `e` of `H` that is a send or a write, unread (no receive and no read takes it), last in the
insertion order; a target `r` of `H` (a receive or a read) not causally before `e`.

* `base H r e` = `K := H.E \ (Deleted ∪ {r, e})`, `delList`: Must's.
* `base_closedX`: `K` is `porf`-closed given `RevisitCondition` of the
  deleted **sends and writes** (Must assumes it for deleted sends only).
* `revCond_iff_replayX`: `RevisitCondition(H, d, e)` for `d ∈ Deleted ∪ {r}` iff `K` is closed and
  the canonical replay from `H|K` of `r :: Deleted` reproduces `H \ {e}`; the `co` clause of the
  write condition is the `CoLast` conjunct of the replay (`Replay.lean`).
* `revCond_iff_replay_stepX`: the same for `H = c.add e` (`e = next(c)`, a write placed
  `co`-last, the maximal placement), with `RevisitCondition(H, e, e)` (which holds: unread, `co`-last).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : ModelX Q} {P : Program Q} {tie : Tie Q}

namespace Config

/-- The replay base `K := H.E \ (Deleted ∪ {r, e})` (Must's `base`). -/
noncomputable def base (H : Config Q) (r e : Ev Q) : Finset (Ev Q) :=
  H.G.events \ insert r (insert e (H.del r e))

/-- `Deleted` in insertion order (Must's `delList`). -/
noncomputable def delList (H : Config Q) (r e : Ev Q) : List (Ev Q) :=
  H.order.filter (fun d => decide (d ∈ H.del r e))

variable {H : Config Q} {r e : Ev Q}

theorem mem_base {x : Ev Q} :
    x ∈ H.base r e ↔ x ∈ H.G.events ∧ x ≠ r ∧ x ≠ e ∧ x ∉ H.del r e := by
  unfold base
  simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]

/-- A kept event other than `r`, `e` is in `Previous(d)` of every deleted `d` (the step of
Must's `del_src'` common to sends and writes). -/
theorem prev_of_kept (hH : H.InvE M P) {q d : Ev Q} (hq : q ∈ H.G.events) (hqd : q ∉ H.del r e)
    (hqr : q ≠ r) (hqe : q ≠ e) (hd : d ∈ H.del r e) : q ∈ H.prev d e := by
  refine mem_prev.mpr ⟨hq, ?_⟩
  by_cases hp : H.G.porf q e
  · exact Or.inr hp
  · left
    have hnot : ¬ H.pos r < H.pos q := fun h => hqd (mem_del.mpr ⟨hq, hqe, h, hp⟩)
    have hne : H.pos q ≠ H.pos r := fun h => hqr ((pos_inj ((hH.mem q).mpr hq)).mp h)
    have := (mem_del.mp hd).2.2.1
    omega

/-- `base_closedX`: `K` is `porf`-closed for an unread `po`-maximal send or write `e`,
a target `r` (receive or read) not causally before `e`, and `RevisitCondition` of the deleted
sends **and writes**. -/
theorem base_closed (hH : H.InvE M P) (hek : e.IsSend ∨ e.IsWrite)
    (hread : ∀ r', H.G.rf r' ≠ some (.snd e) ∧ H.G.mrf r' ≠ some (.w e))
    (hmax : ∀ a, ¬ H.G.po e a) (hrk : r.IsRecv ∨ r.IsRead) (hnp : ¬ H.G.porf r e)
    (hsend : ∀ d ∈ H.del r e, d.IsSend → RevCond tie H d e)
    (hwrite : ∀ d ∈ H.del r e, d.IsWrite → RevCond tie H d e) : H.G.Closed (H.base r e) := by
  intro a b hab hb
  have hb := Finset.mem_coe.mp hb
  obtain ⟨hbH, hbK⟩ := Finset.mem_inter.mp hb
  obtain ⟨-, hbr, hbe, hbd⟩ := mem_base.mp hbK
  have haH := (hH.wf.mem_of_porfStep hab).1
  have hrS : ¬ r.IsSend := fun h => by
    rcases hrk with h' | h'
    · exact h.not_isRecv h'
    · exact h'.not_isSend h
  have hrW : ¬ r.IsWrite := fun h => by
    rcases hrk with h' | h'
    · exact h.not_isRecv h'
    · exact h'.not_isWrite h
  refine Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨haH, mem_base.mpr ⟨haH, ?_, ?_, ?_⟩⟩)
  · rintro rfl
    rcases hab with hpo | ⟨-, hrf⟩ | ⟨-, hm⟩
    · exact hbd (po_del hH hnp hpo)
    · exact hrS (hH.wf.rf_match _ _ hrf).isSend
    · obtain ⟨-, x, -, hx⟩ := hH.wf.mrf_mem _ _ hm
      exact hrW hx.isWrite
  · rintro rfl
    rcases hab with hpo | ⟨-, hrf⟩ | ⟨-, hm⟩
    · exact hmax b hpo
    · exact (hread b).1 hrf
    · exact (hread b).2 hm
  · have hbe' : b ≠ e := hbe
    rcases hab with hpo | ⟨-, hrf⟩ | ⟨-, hm⟩
    · exact del_po hH hpo hbd
    · intro had
      have haS := (hH.wf.rf_match _ _ hrf).isSend
      exact RevCond.of_send (hsend a had haS) haS b (prev_of_kept hH hbH hbd hbr hbe' had)
        (hH.wf.rf_some hrf).2 hrf
    · intro had
      obtain ⟨-, x, -, hx⟩ := hH.wf.mrf_mem _ _ hm
      exact RevCond.of_write (hwrite a had hx.isWrite) hx.isWrite b
        (prev_of_kept hH hbH hbd hbr hbe' had) hm

/-- The graph on `K` is consistent. -/
theorem base_cons (hH : H.InvE M P) (hK : H.G.Closed (H.base r e)) :
    M.cons (H.G.restrict (H.base r e)) :=
  M.prefixClosed _ _ hH.cons hK

/-- The graph on `K` is an execution of `P`. -/
theorem base_exec (hH : H.InvE M P) (hK : H.G.Closed (H.base r e)) :
    P.Exec (H.G.restrict (H.base r e)) := by
  refine Program.exec_restrict hH.exec fun a b hab hb => ?_
  have := Finset.mem_coe.mp (hK (Or.inl hab) (Finset.mem_coe.mpr
    (Finset.mem_inter.mpr ⟨hab.2.1, hb⟩)))
  exact (Finset.mem_inter.mp this).2

/-- At the turn of `d ∈ Deleted ∪ {r}` the replay has added `K` and the events listed before
`d`: on the events of `H` this is `Previous(d) \ {d}` (Must's `base_before_iff`). -/
theorem base_before_iff (hH : H.InvE M P) (hlast : ∀ x ∈ H.G.events, x ≠ e → H.pos x < H.pos e)
    (hre : r ≠ e) (hr : r ∈ H.G.events) {d : Ev Q} (hd : d ∈ insert r (H.del r e)) {x : Ev Q}
    (hx : x ∈ H.G.events) :
    x ∈ H.base r e ∪ before (r :: H.delList r e) d ↔ x ∈ H.prev d e ∧ x ≠ d := by
  have hirr := hH.wf.porf_irrefl
  rw [Finset.mem_union, mem_base, mem_prev]
  by_cases hdr : d = r
  · subst hdr
    rw [before_cons_self]
    simp only [Finset.notMem_empty, or_false]
    have hlr := hlast d hr hre
    constructor
    · rintro ⟨-, hxr, hxs, hxd⟩
      refine ⟨⟨hx, ?_⟩, hxr⟩
      by_cases hp : H.G.porf x e
      · exact Or.inr hp
      · exact Or.inl (not_lt.mp fun h => hxd (mem_del.mpr ⟨hx, hxs, h, hp⟩))
    · rintro ⟨⟨-, hp⟩, hxr⟩
      refine ⟨hx, hxr, ?_, fun hd' => ?_⟩
      · rintro rfl
        rcases hp with h | h
        · omega
        · exact hirr _ h
      · obtain ⟨-, -, h1, h2⟩ := mem_del.mp hd'
        rcases hp with h | h
        · omega
        · exact h2 h
  · have hdd : d ∈ H.del r e := (Finset.mem_insert.mp hd).resolve_left hdr
    obtain ⟨hdH, hde, hrd, hns⟩ := mem_del.mp hdd
    have hle := hlast d hdH hde
    rw [before_cons_of_ne (Ne.symm hdr), Finset.mem_insert, delList,
      mem_before_filter (fun d' => decide (d' ∈ H.del r e)) H.order ((hH.mem d).mpr hdH)
        (by simpa using hdd)]
    simp only [decide_eq_true_eq]
    have hpos : ∀ y, H.pos y = H.order.idxOf y := fun _ => rfl
    constructor
    · rintro (⟨-, hxr, hxs, hxd⟩ | rfl | ⟨-, hxd, hlt⟩)
      · refine ⟨⟨hx, ?_⟩, fun h => hxd (h ▸ hdd)⟩
        by_cases hp : H.G.porf x e
        · exact Or.inr hp
        · have := not_lt.mp fun h => hxd (mem_del.mpr ⟨hx, hxs, h, hp⟩)
          exact Or.inl (by omega)
      · exact ⟨⟨hx, Or.inl (by omega)⟩, fun h => hdr h.symm⟩
      · refine ⟨⟨hx, Or.inl (by rw [hpos, hpos]; omega)⟩, ?_⟩
        rintro rfl
        exact lt_irrefl _ hlt
    · rintro ⟨⟨-, hp⟩, hxd'⟩
      by_cases hxr : x = r
      · exact Or.inr (Or.inl hxr)
      by_cases hxs : x = e
      · subst hxs
        rcases hp with h | h
        · omega
        · exact absurd h (hirr _)
      by_cases hxd : x ∈ H.del r e
      · obtain ⟨-, -, -, hxn⟩ := mem_del.mp hxd
        have hle' : H.pos x ≤ H.pos d := hp.resolve_right hxn
        have hne : H.pos x ≠ H.pos d := fun h => hxd' ((pos_inj ((hH.mem x).mpr hx)).mp h)
        refine Or.inr (Or.inr ⟨(hH.mem x).mpr hx, hxd, ?_⟩)
        rw [← hpos, ← hpos]
        omega
      · exact Or.inl ⟨hx, hxr, hxs, hxd⟩

/-- A write in the coherence list of the context of `q` is in `Previous(q)`. -/
theorem mem_prev_of_ctx_co {q x : Ev Q} {y : Loc} (h : x ∈ (H.ctx q e).co y) :
    x ∈ H.prev q e := by
  simp only [ctx, Graph.remove, restrict_co, List.mem_filter, decide_eq_true_eq] at h
  exact h.1.2

/-- For a receive, ND event or read of `H`, the canonical choice in the context is its source
and outcome iff `RevisitCondition` holds (Must's `canon_iff_revCond`, with reads). -/
theorem canon_iff_revCond {M' : ModelX Q} (hT : TieQ9E M' tie) (hH : H.InvE M P) {d : Ev Q}
    (hd : d ∈ H.G.events) (hk : d.IsRecv ∨ d.IsND ∨ d.IsRead) :
    Canon tie (H.ctx d e) d (H.G.rf d) (H.G.mrf d) (H.G.nd d) ↔ RevCond tie H d e := by
  have hw := hH.wf
  set X := H.ctx d e with hXdef
  have hXs : X.Supp := (hw.supp.restrict _).restrict _
  rcases hk with hR | hN | hRd
  · have hnd : H.G.nd d = none := hw.nd_none (Or.inr hR.not_isND)
    have hmn : H.G.mrf d = none := hw.mrf_none (Or.inr fun h => h.not_isRecv hR)
    rcases hR.recvB_or_recvNB with hB | hNB
    · rw [revCond_recvB hB]
      constructor
      · intro h
        obtain ⟨s'', -, ht, hrf, -⟩ := h.recvB hB
        exact ⟨s'', hrf, ht⟩
      · rintro ⟨s', hrf, ht⟩
        obtain ⟨s₂, hs₂, -, hid⟩ := hT.1 X d _ hXs ht
        rw [Prod.mk.injEq] at hid
        have hs₂X := ((Graph.mem_S _).mp hs₂).1
        have hs₂H : s₂ ∈ H.G.events := by
          simp only [hXdef, ctx, Graph.remove, restrict_events, Finset.mem_inter] at hs₂X
          exact hs₂X.1.1
        have := hw.idx_inj s₂ hs₂H s' (hw.rf_mem _ _ hrf) hid.1 hid.2
        subst this
        exact Canon.intro (fun _ => ⟨s₂, hs₂X, ht, hrf, hmn, hnd⟩)
          (fun h => absurd hB (Ev.not_isRecvB_of_isRecvNB h))
          (fun h => absurd hR h.not_isRecv) (fun h => absurd hR h.not_isRecv)
          (fun h => absurd hR h)
    · rw [revCond_recvNB hNB]
      constructor
      · intro h; exact (h.recvNB hNB).1
      · intro h
        exact Canon.intro (fun h' => absurd h' (Ev.not_isRecvB_of_isRecvNB hNB))
          (fun _ => ⟨h, hmn, hnd⟩) (fun h' => absurd hR h'.not_isRecv)
          (fun h' => absurd hR h'.not_isRecv) (fun h' => absurd hR h')
  · rw [revCond_nd hN]
    have hrf : H.G.rf d = none := hw.rf_none (Or.inr hN.not_isRecv)
    have hmn : H.G.mrf d = none := hw.mrf_none (Or.inr fun h => h.not_isND hN)
    obtain ⟨v, hv⟩ := hw.exists_nd hd hN
    constructor
    · intro h
      obtain ⟨-, -, w, hw', hw''⟩ := h.nd hN
      rw [hw', hw'']
    · intro h
      rw [hv] at h
      exact Canon.intro (fun h' => absurd h'.isRecv hN.not_isRecv)
        (fun h' => absurd h'.isRecv hN.not_isRecv)
        (fun _ => ⟨hrf, hmn, v, h.symm, hv⟩) (fun h' => absurd hN h'.not_isND)
        (fun _ h' => absurd hN h')
  · rw [revCond_read hRd]
    have hrf : H.G.rf d = none := hw.rf_none (Or.inr hRd.not_isRecv)
    have hnd : H.G.nd d = none := hw.nd_none (Or.inr hRd.not_isND)
    constructor
    · intro h
      obtain ⟨-, hx, -⟩ := h.read hRd
      exact hx
    · intro h
      exact Canon.intro (fun h' => absurd h' hRd.not_isRecvB)
        (fun h' => absurd h' hRd.not_isRecvNB) (fun h' => absurd h' hRd.not_isND)
        (fun _ => ⟨hrf, h, hnd⟩) (fun _ _ h' => absurd hRd h')

/-- An event that is not a receive, ND event or read has the canonical choice `(none, none,
none)`, which is its value in a well-formed graph (Must's `canon_other`). -/
theorem canon_other {F X : Graph Q} (hF : F.Wf) {d : Ev Q} (hR : ¬ d.IsRecv) (hN : ¬ d.IsND)
    (hRd : ¬ d.IsRead) : Canon tie X d (F.rf d) (F.mrf d) (F.nd d) :=
  Canon.intro (fun h => absurd h.isRecv hR) (fun h => absurd h.isRecv hR) (fun h => absurd h hN)
    (fun h => absurd h hRd)
    (fun _ _ _ => ⟨hF.rf_none (Or.inr hR), hF.mrf_none (Or.inr hRd), hF.nd_none (Or.inr hN)⟩)

/-- `revCond_iff_replayX` (Must's `revCond_iff_replay` with memory). -/
theorem revCond_iff_replay {M' : ModelX Q} (hT : TieQ9E M' tie) (hH : H.InvE M P) (he : e ∈ H.G.events)
    (hek : e.IsSend ∨ e.IsWrite)
    (hread : ∀ r', H.G.rf r' ≠ some (.snd e) ∧ H.G.mrf r' ≠ some (.w e))
    (hlast : ∀ x ∈ H.G.events, x ≠ e → H.pos x < H.pos e) (hr : r ∈ H.G.events)
    (hrk : r.IsRecv ∨ r.IsRead) (hnp : ¬ H.G.porf r e) :
    (∀ d ∈ insert r (H.del r e), RevCond tie H d e) ↔
      H.G.Closed (H.base r e) ∧
        Replay tie P (H.G.restrict (H.base r e)) (r :: H.delList r e) (H.G.remove {e}) := by
  have hw := hH.wf
  have hmax : ∀ a, ¬ H.G.po e a := fun a h => by
    have h1 := hH.pos_lt h
    have hne : a ≠ e := by
      rintro rfl
      exact lt_irrefl _ h.2.2.2
    have h2 := hlast a h.2.1 hne
    omega
  have hre : r ≠ e := by
    rintro rfl
    rcases hrk with h | h <;> rcases hek with h' | h'
    · exact h'.not_isRecv h
    · exact h'.not_isRecv h
    · exact h.not_isSend h'
    · exact h.not_isWrite h'
  have hrW : ¬ r.IsWrite := fun h => by
    rcases hrk with h' | h'
    · exact h.not_isRecv h'
    · exact h'.not_isWrite h
  have hrd : r ∉ H.del r e := fun h => lt_irrefl _ (mem_del.mp h).2.2.1
  have hmemD : ∀ x, x ∈ H.delList r e ↔ x ∈ H.del r e := by
    intro x
    unfold delList
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨(hH.mem x).mpr (mem_del.mp h).1, h⟩⟩
  have hmemL : ∀ x, x ∈ r :: H.delList r e ↔ x ∈ insert r (H.del r e) := by
    intro x
    rw [List.mem_cons, hmemD, Finset.mem_insert]
  have hnd : (r :: H.delList r e).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hrd ((hmemD r).mp h), hH.nodup.filter _⟩
  have hmem : ∀ d ∈ r :: H.delList r e, d ∈ H.G.events ∧ d ∉ H.base r e := by
    intro d hd
    rcases Finset.mem_insert.mp ((hmemL d).mp hd) with rfl | hdd
    · exact ⟨hr, fun h => (mem_base.mp h).2.1 rfl⟩
    · exact ⟨(mem_del.mp hdd).1, fun h => (mem_base.mp h).2.2.2 hdd⟩
  have hpw : (r :: H.delList r e).Pairwise (fun a b => ¬ H.G.po b a) := by
    refine List.pairwise_cons.mpr ⟨fun d hd h => ?_, hH.po.filter _⟩
    have h1 := hH.pos_lt h
    have h2 := (mem_del.mp ((hmemD d).mp hd)).2.2.1
    omega
  have hpre : ∀ d ∈ r :: H.delList r e, ∀ a, H.G.po a d →
      a ∈ H.base r e ∨ a ∈ r :: H.delList r e := by
    intro d _ a ha
    by_cases har : a = r
    · exact Or.inr (har ▸ List.mem_cons_self)
    by_cases has : a = e
    · exact absurd (has ▸ ha) (hmax d)
    by_cases had : a ∈ H.del r e
    · exact Or.inr (List.mem_cons_of_mem _ ((hmemD a).mpr had))
    · exact Or.inl (mem_base.mpr ⟨ha.1, har, has, had⟩)
  have hsuc : ∀ b ∈ H.base r e, ∀ a ∈ r :: H.delList r e, ¬ H.G.po a b := by
    intro b hb a ha hab
    obtain ⟨-, -, -, hbd⟩ := mem_base.mp hb
    rcases Finset.mem_insert.mp ((hmemL a).mp ha) with rfl | had
    · exact hbd (po_del hH hnp hab)
    · exact del_po hH hab hbd had
  have hfin : H.G.restrict (H.base r e ∪ (r :: H.delList r e).toFinset) = H.G.remove {e} := by
    unfold Graph.remove
    refine hw.supp.restrict_congr fun x hx => ?_
    rw [Finset.mem_union, List.mem_toFinset, hmemL, Finset.mem_insert, mem_base,
      Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (⟨-, -, hxs, -⟩ | rfl | hd)
      · exact ⟨hx, hxs⟩
      · exact ⟨hx, hre⟩
      · exact ⟨hx, (mem_del.mp hd).2.1⟩
    · rintro ⟨-, hxs⟩
      by_cases hxr : x = r
      · exact Or.inr (Or.inl hxr)
      by_cases hxd : x ∈ H.del r e
      · exact Or.inr (Or.inr hxd)
      · exact Or.inl ⟨hx, hxr, hxs, hxd⟩
  have hctx : ∀ d ∈ r :: H.delList r e,
      H.G.restrict (H.base r e ∪ before (r :: H.delList r e) d) = H.ctx d e := by
    intro d hd
    unfold ctx Graph.remove
    rw [restrict_restrict]
    refine hw.supp.restrict_congr fun x hx => ?_
    rw [base_before_iff hH hlast hre hr ((hmemL d).mp hd) hx]
    simp only [Finset.mem_inter, restrict_events, Finset.mem_sdiff, Finset.mem_singleton]
    tauto
  have hcl : ∀ d ∈ r :: H.delList r e,
      CoLast H.G (H.base r e ∪ before (r :: H.delList r e) d) d ↔
        ∀ x, d.IsWriteOf x → ∀ y ∈ H.G.co x, y ∈ H.prev d e → y = d ∨ (H.G.co x).Before y d := by
    intro d hd
    unfold CoLast
    refine forall₂_congr fun x hx => forall₂_congr fun y hy => ?_
    rw [base_before_iff hH hlast hre hr ((hmemL d).mp hd) (hw.co_sub hy)]
    constructor
    · intro h hyp
      by_cases hyd : y = d
      · exact Or.inl hyd
      · exact Or.inr (h ⟨hyp, hyd⟩)
    · rintro h ⟨hyp, hyd⟩
      exact (h hyp).resolve_left hyd
  have hrep := replay_restrict_iff (tie := tie) hw hH.exec (r :: H.delList r e) (H.base r e)
    hnd hmem hpw hpre hsuc
  rw [hfin, canonList_iff _ _ hnd] at hrep
  rw [hrep]
  constructor
  · intro hc
    refine ⟨base_closed hH hek hread hmax hrk hnp (fun d hd _ => hc d (Finset.mem_insert_of_mem hd))
      (fun d hd _ => hc d (Finset.mem_insert_of_mem hd)), fun d hd => ⟨?_, ?_⟩⟩
    · rw [hctx d hd]
      have hdH := (hmem d hd).1
      by_cases hk : d.IsRecv ∨ d.IsND ∨ d.IsRead
      · exact (canon_iff_revCond hT hH hdH hk).mpr (hc d ((hmemL d).mp hd))
      · exact canon_other hw (fun h => hk (Or.inl h)) (fun h => hk (Or.inr (Or.inl h)))
          (fun h => hk (Or.inr (Or.inr h)))
    · rw [hcl d hd]
      intro x hx
      exact ((revCond_write hx.isWrite).mp (hc d ((hmemL d).mp hd))).2 x hx
  · rintro ⟨hK, hall⟩
    have hall' : ∀ d ∈ insert r (H.del r e),
        Canon tie (H.ctx d e) d (H.G.rf d) (H.G.mrf d) (H.G.nd d) := by
      intro d hd
      rw [← hctx d ((hmemL d).mpr hd)]
      exact (hall d ((hmemL d).mpr hd)).1
    -- a receive or read of `Deleted ∪ {r}` does not read outside its context
    have hsrc : ∀ q ∈ insert r (H.del r e), ∀ d, H.G.rf q = some (.snd d) → d ∈ H.prev q e := by
      intro q hq d hrf
      have hqR : q.IsRecv := (hw.rf_some hrf).2
      rcases hqR.recvB_or_recvNB with hB | hNB
      · obtain ⟨s'', hs'', -, hrf', -⟩ := (hall' q hq).recvB hB
        rw [hrf, Option.some.injEq, Src.snd.injEq] at hrf'
        subst hrf'
        exact (mem_ctx.mp hs'').1
      · rw [(hall' q hq).recvNB hNB |>.1] at hrf
        cases hrf
    have hmsrc : ∀ q ∈ insert r (H.del r e), ∀ d, H.G.mrf q = some (.w d) → d ∈ H.prev q e := by
      intro q hq d hm
      have hqR : q.IsRead := (hw.mrf_some hm).2
      obtain ⟨-, ⟨x, -, hx⟩, -⟩ := (hall' q hq).read hqR
      rw [hm, Option.some.injEq] at hx
      exact mem_prev_of_ctx_co (List.mem_of_getLast? (maxWrite_eq_w.mp hx.symm))
    -- the reader of a deleted event is outside `Previous`
    have hpos_src : ∀ d ∈ H.del r e, ∀ q ∈ H.prev d e, (q ∈ insert r (H.del r e) →
        d ∈ H.prev q e) → q ∉ H.base r e → q ≠ e → q = d := by
      intro d hdd q hq hsq hqK hqe
      obtain ⟨-, -, hrd', hnd'⟩ := mem_del.mp hdd
      have hqH := (mem_prev.mp hq).1
      by_cases hqr : q = r
      · subst hqr
        rcases (mem_prev.mp (hsq (Finset.mem_insert_self _ _))).2 with h | h
        · omega
        · exact absurd h hnd'
      by_cases hqd : q ∈ H.del r e
      · have hpq := (mem_prev.mp (hsq (Finset.mem_insert_of_mem hqd))).2
        have hqd' := (mem_prev.mp hq).2
        obtain ⟨-, -, -, hqn⟩ := mem_del.mp hqd
        have h1 : H.pos d ≤ H.pos q := hpq.resolve_right hnd'
        have h2 : H.pos q ≤ H.pos d := hqd'.resolve_right hqn
        exact (pos_inj ((hH.mem q).mpr hqH)).mp (le_antisymm h2 h1)
      · exact absurd (mem_base.mpr ⟨hqH, hqr, hqe, hqd⟩) hqK
    intro d hd
    have hdL := (hmemL d).mpr hd
    have hdH : d ∈ H.G.events := (hmem d hdL).1
    by_cases hk : d.IsRecv ∨ d.IsND ∨ d.IsRead
    · exact (canon_iff_revCond hT hH hdH hk).mp (hall' d hd)
    have hdR : ¬ d.IsRecv := fun h => hk (Or.inl h)
    have hdRd : ¬ d.IsRead := fun h => hk (Or.inr (Or.inr h))
    have hdd : d ∈ H.del r e := (Finset.mem_insert.mp hd).resolve_left fun h => by
      rcases hrk with h' | h'
      · exact hdR (h ▸ h')
      · exact hdRd (h ▸ h')
    -- a kept reader would make the deleted `d` a member of `K`
    have hnotK : ∀ q, H.G.porfStep d q → q ∉ H.base r e := fun q hdq hqK => by
      have := Finset.mem_coe.mp (hK hdq (Finset.mem_coe.mpr
        (Finset.mem_inter.mpr ⟨(mem_base.mp hqK).1, hqK⟩)))
      exact (mem_base.mp (Finset.mem_inter.mp this).2).2.2.2 hdd
    by_cases hdW : d.IsWrite
    · refine (revCond_write hdW).mpr ⟨fun q hq hm => ?_, ?_⟩
      · have hqR : q.IsRead := (hw.mrf_some hm).2
        have hqe : q ≠ e := by
          rintro rfl
          rcases hek with h | h
          · exact hqR.not_isSend h
          · exact hqR.not_isWrite h
        have := hpos_src d hdd q hq (fun hq' => hmsrc q hq' d hm)
          (hnotK q (Or.inr (Or.inr ⟨(hw.mrf_some hm).1, hm⟩))) hqe
        subst this
        exact hdW.not_isRead hqR
      · exact (hcl d hdL).mp (hall d hdL).2
    · have hdN : ¬ d.IsND := fun h => hk (Or.inr (Or.inl h))
      rw [revCond_other hdR hdN hdRd hdW]
      intro q hq hqR hrf
      have hqe : q ≠ e := by
        rintro rfl
        rcases hek with h | h
        · exact h.not_isRecv hqR
        · exact h.not_isRecv hqR
      have := hpos_src d hdd q hq (fun hq' => hsrc q hq' d hrf)
        (hnotK q (Or.inr (Or.inl ⟨(hw.rf_some hrf).1, hrf⟩))) hqe
      subst this
      exact hdR hqR

end Config

end Mixed.Pf
