import Mazurkiewicz.Mixed.Proof.Complete

/-!
# Mixed M2: replay facts, the loop of Algorithm 2 and the break (Case 2 of `GetNext`)

Mirrors `Must/Replay.lean` (`Canon.exists`, `CanonStep.det`, `replay_det`), `Must/GetNext.lean`
(`Replay.pfx`, `maxCompletion_*`), `Must/PrefixExt.lean` (`availPrefix`), `Must/GetNextSpec.lean`
(`Ctx`, `LoopInv` facts, `loopInv_of_call`, `loop_exists`) and `Must/GetNextRev.lean` (the break
facts).

Coherence: a canonically replayed write is `co`-last (`Graph.add`). `G ⊑ G.add e …` holds for a
fresh event with sources in `G` (`isPrefixOf_add`: restriction filters `co`, and `e` is the only
new element). The guard graph `H = c + p₀` (`p₀` `co`-last) is compared with `c`, never with
`G_t`; causal facts between `G_t` and `H` are transferred through `G_p ⊑ c.G` (`porf` ignores
`co`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : Model Q} {P : Program Q} {tie : Tie Q}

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

/-- The ND set of the next event of a thread is non-empty (`Program.nd_ne`). -/
theorem ndSet_nonempty {G : Graph Q} {t : Tid} {e : Ev Q} (hn : P.nextEv G t = some e)
    (hN : e.IsND) : e.ndSet.Nonempty := by
  unfold Program.nextEv at hn
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hn
  cases l with
  | msg l =>
    obtain ⟨S, rfl⟩ := (Must.Lab.isND_iff l).mp hN
    have := P.nd_ne _ _ S hl
    simpa [Ev.ndSet, Must.Lab.ndSet] using this
  | mem a => exact hN.elim

/-- Must's `Canon.exists`: on a consistent graph, canonical choices exist for an available
event. -/
theorem Canon.exists (hT : TieQ9 M tie) {G : Graph Q} (hG : M.cons G) {e : Ev Q}
    (he : e ∈ M.availM P G) : ∃ src msrc out, Canon tie G e src msrc out := by
  have hGw := M.wf _ hG
  obtain ⟨t, -, hn, hu⟩ := M.mem_availM_iff'.mp he
  rcases e.cases_kind with hR | hS | hN | hL | hRd | hW
  · rcases hR.recvB_or_recvNB with hB | hNB
    · have hex : ∃ s ∈ G.S, M.cons (G.add e (some (.snd s)) none none) :=
        hu.resolve_left (not_not.mpr hB)
      obtain ⟨id, hid⟩ := Option.isSome_iff_exists.mp (hT.2 G e hGw.supp hex)
      obtain ⟨s, hs, -, rfl⟩ := hT.1 G e _ hGw.supp hid
      exact ⟨_, _, _, Canon.intro (fun _ => ⟨s, ((Graph.mem_S _).mp hs).1, hid, rfl, rfl, rfl⟩)
        (fun h => absurd hB (Ev.not_isRecvB_of_isRecvNB h)) (fun h => absurd hR h.not_isRecv)
        (fun h => absurd hR h.not_isRecv) (fun h => absurd hR h)⟩
    · exact ⟨_, _, _, Canon.intro (fun h => absurd h (Ev.not_isRecvB_of_isRecvNB hNB))
        (fun _ => ⟨rfl, rfl, rfl⟩) (fun h => absurd hR h.not_isRecv)
        (fun h => absurd hR h.not_isRecv) (fun h => absurd hR h)⟩
  · exact ⟨_, _, _, Canon.intro (fun h => absurd h.isRecv hS.not_isRecv)
      (fun h => absurd h.isRecv hS.not_isRecv) (fun h => absurd h hS.not_isND)
      (fun h => absurd hS h.not_isSend) (fun _ _ _ => ⟨rfl, rfl, rfl⟩)⟩
  · obtain ⟨v, hv⟩ := Must.minVal_isSome (ndSet_nonempty hn hN)
    exact ⟨_, _, _, Canon.intro (fun h => absurd h.isRecv hN.not_isRecv)
      (fun h => absurd h.isRecv hN.not_isRecv) (fun _ => ⟨rfl, rfl, v, hv, rfl⟩)
      (fun h => absurd hN h.not_isND) (fun _ h => absurd hN h)⟩
  · exact ⟨_, _, _, Canon.intro (fun h => absurd h.isRecv hL.not_isRecv)
      (fun h => absurd h.isRecv hL.not_isRecv) (fun h => absurd h hL.not_isND)
      (fun h => absurd hL h.not_isLoc) (fun _ _ _ => ⟨rfl, rfl, rfl⟩)⟩
  · obtain ⟨x, hx⟩ := hRd.exists_loc
    exact ⟨_, _, _, Canon.intro (fun h => absurd h hRd.not_isRecvB)
      (fun h => absurd h hRd.not_isRecvNB) (fun h => absurd h hRd.not_isND)
      (fun _ => ⟨rfl, ⟨x, hx, rfl⟩, rfl⟩) (fun _ _ h => absurd hRd h)⟩
  · exact ⟨_, _, _, Canon.intro (fun h => absurd h hW.not_isRecvB)
      (fun h => absurd h hW.not_isRecvNB) (fun h => absurd h hW.not_isND)
      (fun h => absurd hW h.not_isWrite) (fun _ _ _ => ⟨rfl, rfl, rfl⟩)⟩

/-- Must's `CanonStep.det`. -/
theorem CanonStep.det {G G₁ G₂ : Graph Q} (hG : G.Wf) {e : Ev Q}
    (h₁ : CanonStep tie P G e G₁) (h₂ : CanonStep tie P G e G₂) : G₁ = G₂ := by
  obtain ⟨-, src, msrc, out, hc, rfl⟩ := h₁
  obtain ⟨-, src', msrc', out', hc', rfl⟩ := h₂
  obtain ⟨rfl, rfl, rfl⟩ := hc.unique hG hc'
  rfl

/-- A canonical step from a consistent execution is a step of `⊑` (Must's `CanonStep.pfx`). -/
theorem CanonStep.pfx (hT : TieQ9 M tie) {G G' : Graph Q} (hG : M.cons G) (hE : P.Exec G)
    {e : Ev Q} (h : CanonStep tie P G e G') : Pfx M P G G' := by
  obtain ⟨hn, src, msrc, out, hc, rfl⟩ := h
  have hidx := P.idx_of_nextEv hn
  have hc' := hc.cons hT hG hidx
  exact Pfx.of_isPrefixOf hc' (Program.exec_add hE (M.wf _ hG) hn src msrc out)
    ((M.wf _ hG).isPrefixOf_add hidx)

theorem CanonStep.cons (hT : TieQ9 M tie) {G G' : Graph Q} (hG : M.cons G) {e : Ev Q}
    (h : CanonStep tie P G e G') : M.cons G' := by
  obtain ⟨hn, src, msrc, out, hc, rfl⟩ := h
  exact hc.cons hT hG (P.idx_of_nextEv hn)

/-- Must's `replay_det`. -/
theorem replay_det (hT : TieQ9 M tie) {G : Graph Q} (hG : M.cons G) {l : List (Ev Q)}
    {G₁ G₂ : Graph Q} (h₁ : Replay tie P G l G₁) (h₂ : Replay tie P G l G₂) : G₁ = G₂ := by
  induction h₁ generalizing G₂ with
  | nil => cases h₂; rfl
  | cons hs _ ih =>
    cases h₂ with
    | cons hs' hr' =>
      rw [hs.det (M.wf _ hG) hs'] at ih
      exact ih (hs'.cons hT hG) hr'

/-- Must's `Replay.pfx`: canonical replay from a consistent execution gives a consistent
execution above it (replayed writes `co`-last). -/
theorem Replay.pfx (hT : TieQ9 M tie) {G X : Graph Q} {A : List (Ev Q)} (hG : M.cons G)
    (hE : P.Exec G) (h : Replay tie P G A X) : Pfx M P G X := by
  induction h with
  | nil => exact Pfx.refl hG hE
  | cons hs _ ih =>
    have h1 := hs.pfx hT hG hE
    exact h1.trans (ih h1.cons' h1.exec')

theorem maxCompletion_eq_some_iff (hT : TieQ9 M tie) {G X : Graph Q} {A : List (Ev Q)}
    (hG : M.cons G) : maxCompletion tie P G A = some X ↔ Replay tie P G A X :=
  ⟨maxCompletion_replay, fun h =>
    maxCompletion_of_unique ⟨X, h, fun _ hZ => replay_det hT hG hZ h⟩ h⟩

theorem maxCompletion_nil {G : Graph Q} : maxCompletion tie P G [] = some G :=
  maxCompletion_of_unique ⟨G, .nil G, fun _ hY => by cases hY; rfl⟩ (.nil G)

theorem Replay.snoc {G X Y : Graph Q} {A : List (Ev Q)} {e : Ev Q} (h : Replay tie P G A X)
    (hs : CanonStep tie P X e Y) : Replay tie P G (A ++ [e]) Y := by
  induction h with
  | nil => exact .cons hs (.nil _)
  | cons h₁ _ ih => exact .cons h₁ (ih hs)

theorem maxCompletion_pfx (hT : TieQ9 M tie) {G X : Graph Q} {A : List (Ev Q)} (hG : M.cons G)
    (hE : P.Exec G) (h : maxCompletion tie P G A = some X) : Pfx M P G X :=
  (maxCompletion_replay h).pfx hT hG hE

/-- Must's `maxCompletion_snoc`. -/
theorem maxCompletion_snoc (hT : TieQ9 M tie) {G X : Graph Q} {A : List (Ev Q)} {e : Ev Q}
    (hG : M.cons G) (hE : P.Exec G) (h : maxCompletion tie P G A = some X)
    (he : e ∈ M.availM P X) :
    ∃ Y, maxCompletion tie P G (A ++ [e]) = some Y ∧ CanonStep tie P X e Y ∧ Pfx M P X Y := by
  have hX := maxCompletion_pfx hT hG hE h
  obtain ⟨src, msrc, out, hc⟩ := Canon.exists hT hX.cons' he
  obtain ⟨t, -, hn, -⟩ := M.mem_availM_iff'.mp he
  have hs : CanonStep tie P X e (X.add e src msrc out) := ⟨(nextEv_tid hn) ▸ hn, src, msrc, out, hc, rfl⟩
  exact ⟨_, (maxCompletion_eq_some_iff hT hG).mpr ((maxCompletion_replay h).snoc hs), hs,
    hs.pfx hT hX.cons' hX.exec'⟩

/-! ### `availPrefix` (Must's `PrefixExt`, Definition A.6) -/

theorem mem_availSet {G : Graph Q} {t : Tid} {a : Ev Q} :
    a ∈ G.availSet t ↔ a ∈ G.events ∧ ∃ x ∈ G.events, x.tid = t ∧ (a = x ∨ G.porf a x) := by
  classical
  unfold Graph.availSet
  rw [Finset.mem_filter]

theorem availSet_subset {G : Graph Q} (t : Tid) : G.availSet t ⊆ G.events :=
  fun _ h => (mem_availSet.mp h).1

theorem availPrefix_events {G : Graph Q} {e : Ev Q} :
    (availPrefix G e).events = G.availSet e.tid := by
  unfold availPrefix
  rw [restrict_events]
  exact Finset.inter_eq_right.mpr (availSet_subset _)

theorem Graph.Wf.closed_availSet {G : Graph Q} (hG : G.Wf) (t : Tid) : G.Closed (G.availSet t) := by
  intro a b hab hb
  have hb := mem_availSet.mp (Finset.mem_inter.mp (Finset.mem_coe.mp hb)).2
  have ha := (hG.mem_of_porfStep hab).1
  obtain ⟨x, hx, hxt, hbx⟩ := hb.2
  have hax : G.porf a x := by
    rcases hbx with rfl | hbx
    · exact TransGen.single hab
    · exact TransGen.head hab hbx
  exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨ha, mem_availSet.mpr ⟨ha, x, hx, hxt,
    Or.inr hax⟩⟩)

theorem Pfx.availPrefix {G : Graph Q} (hc : M.cons G) (hE : P.Exec G) (e : Ev Q) :
    Pfx M P (availPrefix G e) G :=
  Pfx.of_isPrefixOf hc hE ⟨_, (M.wf _ hc).closed_availSet e.tid, rfl⟩

theorem availPrefix_pfx_iff {G X Gt : Graph Q} {e : Ev Q} (hG : Pfx M P G Gt)
    (hX : Pfx M P X Gt) : Pfx M P (availPrefix G e) X ↔ G.availSet e.tid ⊆ X.events := by
  constructor
  · intro h
    rw [← availPrefix_events]
    exact h.events_subset
  · intro h
    refine Pfx.of_between ((Pfx.availPrefix hG.cons hG.exec e).trans hG) hX ?_
    rw [availPrefix_events]
    exact h

theorem availSet_subset_of_mem {G X F : Graph Q} {e : Ev Q} (hG : Pfx M P G F)
    (hX : Pfx M P X F) (hn : P.nextEv G e.tid = some e) (heX : e ∈ X.events) :
    G.availSet e.tid ⊆ X.events := by
  intro a ha
  obtain ⟨haG, x, hx, hxt, hax⟩ := mem_availSet.mp ha
  have heF := hX.events_subset heX
  have hidx := P.idx_of_nextEv hn
  have hxe : F.porfStep x e :=
    Or.inl ⟨hG.events_subset hx, heF, hxt, hidx ▸ (hxt ▸ hG.wf.idx_lt_cnt hx)⟩
  have hae : F.porf a e := by
    rcases hax with rfl | hax
    · exact TransGen.single hxe
    · exact TransGen.tail (hG.pre.porf_le hax) hxe
  exact (Finset.mem_inter.mp ((closed_iff_porf F X.events).mp hX.closed hae
    (Finset.mem_inter.mpr ⟨heF, heX⟩))).2

/-! ### Case 2: the context (Must's `Ctx` facts) -/

namespace Ctx

variable {c₀ : Config Q} {Gt : Graph Q} {r₀ p₀ : Ev Q} (hx : Ctx M P c₀ Gt r₀ p₀)
include hx

theorem nextEv : P.nextEv c₀.G r₀.tid = some r₀ := nextEv_of_nextP hx.dom.next

theorem gt_wf : Gt.Wf := hx.dom.pfx.wf'

/-- The two shapes of Case 2: a receive reading a send, a read reading a write. -/
theorem kind :
    (Gt.rf r₀ = some (.snd p₀) ∧ r₀.IsRecv ∧ p₀.IsSend ∧ p₀.Matches r₀) ∨
      (Gt.mrf r₀ = some (.w p₀) ∧ ∃ x, r₀.IsReadOf x ∧ p₀.IsWriteOf x) := by
  rcases hx.src with h | h
  · have hm := hx.gt_wf.rf_match _ _ h
    exact Or.inl ⟨h, hm.isRecv, hm.isSend, hm⟩
  · obtain ⟨-, x, h1, h2⟩ := hx.gt_wf.mrf_mem _ _ h
    exact Or.inr ⟨h, x, h1, h2⟩

theorem p₀_mem : p₀ ∈ Gt.events := by
  rcases hx.src with h | h
  · exact hx.gt_wf.rf_mem _ _ h
  · exact (hx.gt_wf.mrf_mem _ _ h).1

theorem prod : p₀.IsSend ∨ p₀.IsWrite := by
  rcases hx.kind with ⟨-, -, h, -⟩ | ⟨-, x, -, h⟩
  exacts [Or.inl h, Or.inr h.isWrite]

theorem cons_kind : r₀.IsRecv ∨ r₀.IsRead := by
  rcases hx.kind with ⟨-, h, -⟩ | ⟨-, x, h, -⟩
  exacts [Or.inl h, Or.inr h.isRead]

theorem p₀_not_recv : ¬ p₀.IsRecv := by
  rcases hx.prod with h | h
  exacts [h.not_isRecv, h.not_isRecv]

theorem p₀_not_read : ¬ p₀.IsRead := by
  rcases hx.prod with h | h
  exacts [fun h' => h'.not_isSend h, h.not_isRead]

theorem p₀_not_recvB : ¬ p₀.IsRecvB := fun h => hx.p₀_not_recv h.isRecv

theorem p₀_ne_r₀ : p₀ ≠ r₀ := by
  intro h
  rcases hx.cons_kind with h' | h'
  · exact hx.p₀_not_recv (h ▸ h')
  · exact hx.p₀_not_read (h ▸ h')

/-- In a well-formed graph the producer has no sources. -/
theorem p₀_rf_none {G : Graph Q} (hG : G.Wf) : G.rf p₀ = none :=
  hG.rf_none (Or.inr hx.p₀_not_recv)

theorem p₀_mrf_none {G : Graph Q} (hG : G.Wf) : G.mrf p₀ = none :=
  hG.mrf_none (Or.inr hx.p₀_not_read)

/-- The causal step from the producer to the consumer in `G_t`. -/
theorem step_src : Gt.porfStep p₀ r₀ := by
  rcases hx.src with h | h
  · exact Or.inr (Or.inl ⟨hx.dom.mem, h⟩)
  · exact Or.inr (Or.inr ⟨hx.dom.mem, h⟩)

theorem gp_left : Pfx M P c₀.G (prefixExt c₀.G Gt p₀) := hx.dom.pfx.prefixExt_left p₀

theorem gp_right : Pfx M P (prefixExt c₀.G Gt p₀) Gt := hx.dom.pfx.prefixExt_right p₀

theorem nextEv_p₀ : P.nextEv (prefixExt c₀.G Gt p₀) p₀.tid = some p₀ :=
  case2_nextEv_p₀ hx.dom.pfx hx.p₀_mem hx.nmem

theorem p₀_not_mem : p₀ ∉ (prefixExt c₀.G Gt p₀).events :=
  prefixExt_not_mem hx.gt_wf hx.nmem

theorem r₀_not_mem_c₀ : r₀ ∉ c₀.G.events :=
  hx.dom.inv.wf.not_mem_of_idx_eq_cnt (P.idx_of_nextEv hx.nextEv)

theorem r₀_not_mem : r₀ ∉ (prefixExt c₀.G Gt p₀).events := by
  rw [mem_prefixExt hx.dom.pfx.events_subset]
  rintro (h | ⟨-, h⟩)
  · exact hx.r₀_not_mem_c₀ h
  · exact hx.gt_wf.porf_irrefl r₀ (TransGen.tail h hx.step_src)

/-- The test of line 9 fails. -/
theorem not_test : ¬ ∃ c', StepNR M P c₀ c' ∧ Pfx M P c'.G Gt := by
  rintro ⟨c', hs, hp'⟩
  obtain ⟨e, hn, hev, -⟩ := hs.facts
  rw [hx.dom.next] at hn
  cases hn
  have hr : r₀ ∈ c'.G.events := by rw [hev]; exact Finset.mem_insert_self _ _
  have hw := hp'.wf
  have hp₀ : p₀ ∈ c'.G.events := by
    rcases hx.src with h | h
    · rw [← hp'.rf_eq hr] at h
      exact hw.rf_mem _ _ h
    · rw [← hp'.mrf_eq hr] at h
      exact (hw.mrf_mem _ _ h).1
  rw [hev, Finset.mem_insert] at hp₀
  rcases hp₀ with h | h
  · exact hx.p₀_ne_r₀ h
  · exact hx.nmem h

end Ctx

/-! ### The loop invariant (Must's `GetNextSpec`) -/

namespace LoopInv

variable {c₀ c : Config Q} {Gt X : Graph Q} {r₀ p₀ : Ev Q} {A : List (Ev Q)}

theorem replay (hI : LoopInv M tie P c₀ Gt r₀ p₀ c A X) :
    Replay tie P (prefixExt c₀.G Gt p₀) A X := maxCompletion_replay hI.mc

theorem gp_pfx (hT : TieQ9 M tie) (hx : Ctx M P c₀ Gt r₀ p₀)
    (hI : LoopInv M tie P c₀ Gt r₀ p₀ c A X) : Pfx M P (prefixExt c₀.G Gt p₀) X :=
  maxCompletion_pfx hT hx.gp_right.cons hx.gp_right.exec hI.mc

theorem r₀_mem (hI : LoopInv M tie P c₀ Gt r₀ p₀ c A X) : r₀ ∈ A := by
  obtain ⟨A', hA⟩ := hI.head
  rw [hA]
  exact List.mem_cons_self

theorem card_lt (hx : Ctx M P c₀ Gt r₀ p₀) (hI : LoopInv M tie P c₀ Gt r₀ p₀ c A X) :
    c₀.G.events.card < c.G.events.card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hI.base.events_subset, ?_⟩)
  intro h
  exact hx.r₀_not_mem_c₀ (h ▸ hI.sub r₀ hI.r₀_mem)

/-- The events of the thread of `p₀` in `G` are in `G_p`. -/
theorem thr_sub (hT : TieQ9 M tie) (hx : Ctx M P c₀ Gt r₀ p₀)
    (hI : LoopInv M tie P c₀ Gt r₀ p₀ c A X) {x : Ev Q} (hxc : x ∈ c.G.events)
    (hxt : x.tid = p₀.tid) : x ∈ (prefixExt c₀.G Gt p₀).events := by
  have hGpX := hI.gp_pfx hT hx
  have hcX := hI.pfx
  have hn := hx.nextEv_p₀
  have hidx : p₀.idx = (prefixExt c₀.G Gt p₀).cnt p₀.tid := P.idx_of_nextEv hn
  by_cases hlt : x.idx < p₀.idx
  · obtain ⟨y, hy, hyt, hyi⟩ :=
      (hGpX.wf.exists_idx_iff p₀.tid x.idx).mpr (by rw [← hidx]; exact hlt)
    have := hcX.wf'.idx_inj y (hGpX.events_subset hy) x (hcX.events_subset hxc)
      (hyt.trans hxt.symm) hyi
    rwa [this] at hy
  · exfalso
    obtain ⟨z, hz, hzt, hzi⟩ : ∃ z ∈ c.G.events, z.tid = p₀.tid ∧ z.idx = p₀.idx := by
      rcases Nat.lt_or_eq_of_le (not_lt.mp hlt) with h | h
      · obtain ⟨z, hz, hzt, hzi⟩ := hI.inv.wf.idx_contig x hxc p₀.idx h
        exact ⟨z, hz, hzt.trans hxt, hzi⟩
      · exact ⟨x, hxc, hxt, h.symm⟩
    have := hGpX.eq_nextEv hn (hcX.events_subset hz) hzt (hzi.trans hidx)
    exact hI.np₀ (this ▸ hz)

/-- The test of line 16 holds for the next event when it is in `G_p` or is `p₀`. -/
theorem test_of (hT : TieQ9 M tie) (hx : Ctx M P c₀ Gt r₀ p₀)
    (hI : LoopInv M tie P c₀ Gt r₀ p₀ c A X) {e : Ev Q} (hn : M.nextP P c.G = some e)
    (h : e ∈ (prefixExt c₀.G Gt p₀).events ∨ e = p₀) :
    LoopTest M P (prefixExt c₀.G Gt p₀) p₀ c.G e := by
  have hGpX := hI.gp_pfx hT hx
  refine ⟨(availPrefix_pfx_iff hI.pfx hGpX).mpr ?_, h⟩
  rcases h with h | rfl
  · exact availSet_subset_of_mem hI.pfx hGpX (nextEv_of_nextP hn) h
  · intro a ha
    obtain ⟨-, x, hx', hxt, hax⟩ := mem_availSet.mp ha
    have hxGp := hI.thr_sub hT hx hx' hxt
    rcases hax with rfl | hax
    · exact hxGp
    · have := (closed_iff_porf X _).mp hGpX.closed (hI.pfx.pre.porf_le hax)
        (Finset.mem_inter.mpr ⟨hGpX.events_subset hxGp, hxGp⟩)
      exact (Finset.mem_inter.mp this).2

/-- `next(G) ≠ ⊥` in the loop. -/
theorem exists_next (hT : TieQ9 M tie) (hx : Ctx M P c₀ Gt r₀ p₀)
    (hI : LoopInv M tie P c₀ Gt r₀ p₀ c A X) : ∃ e, M.nextP P c.G = some e := by
  have hGpX := hI.gp_pfx hT hx
  by_cases hcX : c.G = X
  · have hav : p₀ ∈ M.availM P (prefixExt c₀.G Gt p₀) :=
      M.mem_availM_iff'.mpr ⟨p₀.tid, tid_mem_of_nextEv hGpX.wf hGpX.exec hx.nextEv_p₀,
        hx.nextEv_p₀, Or.inl hx.p₀_not_recvB⟩
    have hGpc : Pfx M P (prefixExt c₀.G Gt p₀) c.G := hcX ▸ hGpX
    exact nextP_isSome_of_mem (availM_stable hGpc hav hI.np₀)
  · obtain ⟨y, -, -, hy⟩ := exists_avail_of_sPfx (⟨hI.pfx, hcX⟩ : SPfx M P c.G X)
    exact nextP_isSome_of_mem hy

/-- At the break (`next(G) = p₀`), `G = MaxCompletion(G_p, A)` (Must's `eq_of_brk`). -/
theorem eq_of_brk (hT : TieQ9 M tie) (hx : Ctx M P c₀ Gt r₀ p₀)
    (hI : LoopInv M tie P c₀ Gt r₀ p₀ c A X) (hn : M.nextP P c.G = some p₀) : c.G = X := by
  have hGpX := hI.gp_pfx hT hx
  have hcX := hI.pfx
  have hGpGt := hx.gp_right
  have hGt := hx.gt_wf
  have hidx : p₀.idx = c.G.cnt p₀.tid := P.idx_of_nextEv (nextEv_of_nextP hn)
  refine (hcX.eq_of_subset fun x hx' => ?_)
  rcases hI.mem_X.mp hx' with hxGp | hxA
  · rcases (mem_prefixExt hx.dom.pfx.events_subset).mp hxGp with h | ⟨-, hxs⟩
    · exact hI.base.events_subset h
    · obtain ⟨b, hxb, hbs⟩ := TransGen.tail'_iff.mp hxs
      have hbpo : Gt.po b p₀ := by
        rcases hbs with h | ⟨-, hrf⟩ | ⟨-, hm⟩
        · exact h
        · rw [hx.p₀_rf_none hGt] at hrf; cases hrf
        · rw [hx.p₀_mrf_none hGt] at hm; cases hm
      have hbGp : b ∈ (prefixExt c₀.G Gt p₀).events :=
        (mem_prefixExt hx.dom.pfx.events_subset).mpr
          (Or.inr ⟨hbpo.1, TransGen.single (Or.inl hbpo)⟩)
      have hbc : b ∈ c.G.events := by
        obtain ⟨y, hy, hyt, hyi⟩ :=
          (hI.inv.wf.exists_idx_iff p₀.tid b.idx).mpr (by rw [← hidx]; exact hbpo.2.2.2)
        have := hcX.wf'.idx_inj y (hcX.events_subset hy) b (hGpX.events_subset hbGp)
          (hyt.trans hbpo.2.2.1.symm) hyi
        rwa [this] at hy
      rcases reflTransGen_iff_eq_or_transGen.mp hxb with h | h
      · exact h ▸ hbc
      · have h1 := hGpX.pre.porf_le ((hGpGt.pre.porf_iff hbGp).mpr h)
        exact (Finset.mem_inter.mp ((closed_iff_porf X c.G.events).mp hcX.closed h1
          (Finset.mem_inter.mpr ⟨hGpX.events_subset hbGp, hbc⟩))).2
  · exact hI.sub x hxA

/-- Must's `defer_facts`. -/
theorem defer_facts (hT : TieQ9 M tie) (hx : Ctx M P c₀ Gt r₀ p₀)
    (hI : LoopInv M tie P c₀ Gt r₀ p₀ c A X) {e : Ev Q} (hn : M.nextP P c.G = some e)
    (hnt : ¬ LoopTest M P (prefixExt c₀.G Gt p₀) p₀ c.G e) :
    e ∉ (prefixExt c₀.G Gt p₀).events ∧ e ≠ p₀ ∧ e ∉ A ∧
      ∃ Y, maxCompletion tie P (prefixExt c₀.G Gt p₀) (A ++ [e]) = some Y ∧ Pfx M P X Y ∧
        e ∈ Y.events := by
  have heGp : e ∉ (prefixExt c₀.G Gt p₀).events :=
    fun h => hnt (hI.test_of hT hx hn (Or.inl h))
  have hes : e ≠ p₀ := fun h => hnt (hI.test_of hT hx hn (Or.inr h))
  have hec : e ∉ c.G.events :=
    hI.inv.wf.not_mem_of_idx_eq_cnt (P.idx_of_nextEv (nextEv_of_nextP hn))
  have heA : e ∉ A := fun h => hec (hI.sub e h)
  have heX : e ∉ X.events := fun h => by
    rcases hI.mem_X.mp h with h | h
    exacts [heGp h, heA h]
  have hav := availM_stable hI.pfx (Model.mem_availM_of_nextP hn) heX
  obtain ⟨Y, hY, hs, hXY⟩ := maxCompletion_snoc hT hx.gp_right.cons hx.gp_right.exec hI.mc hav
  refine ⟨heGp, hes, heA, Y, hY, hXY, ?_⟩
  obtain ⟨-, src, msrc, out, -, rfl⟩ := hs
  exact Finset.mem_insert_self _ _

end LoopInv

/-- Must's `loopInv_of_call`. -/
theorem loopInv_of_call {c₀ : Config Q} {Gt : Graph Q} {r₀ p₀ : Ev Q}
    (hx : Ctx M P c₀ Gt r₀ p₀) {c : Config Q} {A A' : List (Ev Q)}
    {e : Ev Q} {X' : Graph Q} {S : List (Config Q)} {c₁ : Config Q}
    (hinv : c.Inv M P) (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ c.G.events)
    (hdisj : ∀ x ∈ A, x ∉ (prefixExt c₀.G Gt p₀).events)
    (hfilt : c.order.filter (fun x => decide (x ∈ A)) = A) (hbase : c₀.G.IsPrefixOf c.G)
    (hpre : c₀.order ++ [r₀] <+: c.order ++ [e]) (hn : M.nextP P c.G = some e)
    (hA' : (A' = A ∧ e ∈ (prefixExt c₀.G Gt p₀).events) ∨
      (A' = A ++ [e] ∧ e ∉ (prefixExt c₀.G Gt p₀).events))
    (hhead : ∃ A'', A' = r₀ :: A'') (hp₀ : p₀ ∉ A')
    (hmc : maxCompletion tie P (prefixExt c₀.G Gt p₀) A' = some X')
    (hspec : CallSpec M tie P c X' e S c₁) : LoopInv M tie P c₀ Gt r₀ p₀ c₁ A' X' := by
  have hec : e ∉ c.G.events :=
    hinv.wf.not_mem_of_idx_eq_cnt (P.idx_of_nextEv (nextEv_of_nextP hn))
  have heo : e ∉ c.order := fun h => hec ((hinv.mem e).mp h)
  have hinv₁ := (hspec.path.inv hinv).1
  have hsub₁ : c.G.events ⊆ c₁.G.events := hspec.spfx.1.events_subset
  have hA'mem : ∀ x, x ∈ A' → x ∈ A ∨ x = e := by
    intro x hx'
    rcases hA' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Or.inl hx'
    · simpa using hx'
  have hX' : X'.events = (prefixExt c₀.G Gt p₀).events ∪ A'.toFinset :=
    (maxCompletion_replay hmc).events
  refine ⟨hinv₁, hmc, hspec.pfx, hhead, ?_, ?_, ?_, ?_, hpre.trans hspec.ord, ?_,
    hbase.trans hspec.spfx.1.pre⟩
  · rcases hA' with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact hnd
    · refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton e, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb
      subst hb
      exact fun h => hec (h ▸ hsub a ha)
  · intro x hx'
    rcases hA'mem x hx' with h | rfl
    · exact hsub₁ (hsub x h)
    · exact hspec.mem
  · intro x hx'
    rcases hA' with ⟨rfl, -⟩ | ⟨rfl, he⟩
    · exact hdisj x hx'
    · rcases List.mem_append.mp hx' with h | h
      · exact hdisj x h
      · rw [List.mem_singleton] at h
        exact h ▸ he
  · intro h
    have := hspec.pfx.events_subset h
    rw [hX', Finset.mem_union, List.mem_toFinset] at this
    rcases this with h | h
    · exact hx.p₀_not_mem h
    · exact hp₀ h
  · obtain ⟨L, hL⟩ := hspec.ord
    have hnd₁ := hinv₁.nodup
    rw [← hL] at hnd₁ ⊢
    have hLA : ∀ x ∈ L, x ∉ A' := by
      intro x hxL hxA
      have hd := (List.nodup_append.mp hnd₁).2.2
      rcases hA'mem x hxA with h | rfl
      · have hxo : x ∈ c.order := (hinv.mem x).mpr (hsub x h)
        exact hd x (List.mem_append_left _ hxo) x hxL rfl
      · exact hd x (List.mem_append_right _ (List.mem_singleton_self x)) x hxL rfl
    have hLnil : L.filter (fun x => decide (x ∈ A')) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by simpa using hLA x hx)
    rw [List.filter_append, List.filter_append, hLnil, List.append_nil]
    rcases hA' with ⟨rfl, heGp⟩ | ⟨rfl, -⟩
    · have heA : e ∉ A' := fun h => hdisj e h heGp
      rw [hfilt]
      simp [heA]
    · have : c.order.filter (fun x => decide (x ∈ A ++ [e])) =
          c.order.filter (fun x => decide (x ∈ A)) :=
        List.filter_congr fun x hx => by
          have hxe : x ≠ e := fun h => heo (h ▸ hx)
          simp [hxe]
      rw [this, hfilt]
      simp

/-- Must's `loop_exists`: the loop reaches the break, given `GetNext` on every call from a
configuration with more events than `G_s`. -/
theorem loop_exists (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n) {c₀ : Config Q}
    {Gt : Graph Q} {r₀ p₀ : Ev Q} (hx : Ctx M P c₀ Gt r₀ p₀)
    (IH : ∀ (c : Config Q) (X : Graph Q) (e : Ev Q), CallDom M P c X e →
      c₀.G.events.card < c.G.events.card →
      ∃ S c', GetNext M tie P (.call c X) S c' ∧ CallSpec M tie P c X e S c') :
    ∀ (k : ℕ) (c : Config Q) (A : List (Ev Q)) (X : Graph Q),
      P.threads.length * n - c.G.events.card = k → LoopInv M tie P c₀ Gt r₀ p₀ c A X →
      ∃ S cL AL XL, GetNext M tie P (.loop (prefixExt c₀.G Gt p₀) p₀ c A) S cL ∧
        StepSeq M tie P c S cL ∧ (∀ d ∈ S, c.order <+: d.order ∧ c.G.IsPrefixOf d.G) ∧
        M.nextP P cL.G = some p₀ ∧ LoopInv M tie P c₀ Gt r₀ p₀ cL AL XL := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro c A X hk hI
  obtain ⟨e, hn⟩ := hI.exists_next hT hx
  by_cases hes : e = p₀
  · subst hes
    exact ⟨[], c, A, X, .brk hn (hI.test_of hT hx hn (Or.inr rfl)), .nil c,
      fun _ h => absurd h List.not_mem_nil, hn, hI⟩
  have hcard := hI.card_lt hx
  have keep : ∀ {X' : Graph Q} {S₁ : List (Config Q)} {c₁ : Config Q} {S₂ : List (Config Q)},
      CallSpec M tie P c X' e S₁ c₁ →
      (∀ d ∈ S₂, c₁.order <+: d.order ∧ c₁.G.IsPrefixOf d.G) →
      ∀ d ∈ S₁ ++ S₂, c.order <+: d.order ∧ c.G.IsPrefixOf d.G := by
    intro X' S₁ c₁ S₂ hs₁ hk₂ d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨h1, h2⟩ := hs₁.keep d hd
      exact ⟨(List.prefix_append _ _).trans h1, h2⟩
    · obtain ⟨h1, h2⟩ := hk₂ d hd
      exact ⟨((List.prefix_append _ _).trans hs₁.ord).trans h1, hs₁.spfx.1.pre.trans h2⟩
  have hlt : ∀ {X' : Graph Q} {S₁ : List (Config Q)} {c₁ : Config Q},
      CallSpec M tie P c X' e S₁ c₁ → P.threads.length * n - c₁.G.events.card < k := by
    intro X' S₁ c₁ hs₁
    have hinv₁ := (hs₁.path.inv hI.inv).1
    have h1 := hs₁.spfx.card_lt
    have h2 := card_le_of_bounded hinv₁.wf hinv₁.exec hb
    omega
  by_cases ht : LoopTest M P (prefixExt c₀.G Gt p₀) p₀ c.G e
  · have heGp : e ∈ (prefixExt c₀.G Gt p₀).events := ht.2.resolve_right hes
    obtain ⟨S₁, c₁, h₁, hs₁⟩ :=
      IH c X e ⟨hI.inv, hI.pfx, hn, (hI.gp_pfx hT hx).events_subset heGp⟩ hcard
    have hI₁ : LoopInv M tie P c₀ Gt r₀ p₀ c₁ A X :=
      loopInv_of_call hx hI.inv hI.nodup hI.sub hI.disj hI.filt hI.base
        (hI.ord.trans (List.prefix_append _ _)) hn (Or.inl ⟨rfl, heGp⟩) hI.head
        (fun h => hI.np₀ (hI.sub _ h)) hI.mc hs₁
    obtain ⟨S₂, cL, AL, XL, h₂, hp₂, hk₂, hnL, hIL⟩ := ih _ (hlt hs₁) c₁ A X rfl hI₁
    exact ⟨S₁ ++ S₂, cL, AL, XL, .good hn hes ht hI.mc h₁ h₂, hs₁.path.append hp₂,
      keep hs₁ hk₂, hnL, hIL⟩
  · obtain ⟨heGp, -, -, Y, hY, hXY, heY⟩ := hI.defer_facts hT hx hn ht
    obtain ⟨S₁, c₁, h₁, hs₁⟩ := IH c Y e ⟨hI.inv, hI.pfx.trans hXY, hn, heY⟩ hcard
    obtain ⟨A'', hA''⟩ := hI.head
    have hp₀A : p₀ ∉ A ++ [e] := by
      rw [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h => hI.np₀ (hI.sub _ h), fun h => hes h.symm⟩
    have hI₁ : LoopInv M tie P c₀ Gt r₀ p₀ c₁ (A ++ [e]) Y :=
      loopInv_of_call hx hI.inv hI.nodup hI.sub hI.disj hI.filt hI.base
        (hI.ord.trans (List.prefix_append _ _)) hn (Or.inr ⟨rfl, heGp⟩)
        ⟨A'' ++ [e], by rw [hA'']; rfl⟩ hp₀A hY hs₁
    obtain ⟨S₂, cL, AL, XL, h₂, hp₂, hk₂, hnL, hIL⟩ := ih _ (hlt hs₁) c₁ _ Y rfl hI₁
    exact ⟨S₁ ++ S₂, cL, AL, XL, .defer hn ht hY h₁ h₂, hs₁.path.append hp₂,
      keep hs₁ hk₂, hnL, hIL⟩

end Mixed.Pf

