import Mazurkiewicz.Mixed.Proof.MixDefs
import Mazurkiewicz.Mixed.Proof.P2PModel

/-!
# Mixed with ordered messages per model: the model

* `OrdOK so`: an order on sends such that SC with conditions (b), (c) for `so` (`ConsOrd so`)
  satisfies the model interface: `so ⊆ porf`, it relates sends of one model, a restriction adds
  no order, and an extension by a `porf`-sink adds no order between old events and none from the
  new event. `Model.ofOrd so` is the model.
  - `bc_sink`: an extension by a `porf`-sink that reads no send keeps (b), (c); this gives the
    clauses of sends, block and error events, ND events, `⊥`-receives, reads, writes, and the
    placement of a write anywhere in `co` (`ConsOrd.addAt`).
  - `ConsOrd.ext_recvB`: a `porf`-minimal unread matching send is a consistent source of a fresh
    blocking receive (a matching send `so`-before it would be `porf`-before it; a new instance of
    (c) is an instance of (b) in the old graph).
  - `ConsOrd.restrict`: the argument of `ConsP2P.restrict`, for every such order.
* `OrdOK` holds for `soP2P`, `soCD`, `soMix`, `soFifo`. `Model.mix` (consistency `ConsMix`),
  `Model.fifo` (consistency `ConsFifo`).
* `consMix_ofMust_iff`: on an embedded Must graph, `ConsMix` is Must's `ConsOf` for the models
  `p2p` and `cd`; without mailbox sends it is Must's `Model.comb` consistency.
* Conservativity: `reachX_congr` (models agreeing on the graphs of a program have the same
  search); a program without `p2p` and `cd` sends has the search of `Model.sc`, without `cd`
  sends the search of `Model.p2p`, and with `cd` sends only the search of `Model.fifo`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation

variable {Q : Type}

/-! ### Events -/

namespace Ev

theorem SendOf.lab {a : Ev Q} {m : Comm} (h : a.SendOf m) : ∃ d v, a.lab = .msg (.send m d v) := by
  rcases a with ⟨t, i, ((⟨ra, vals⟩ | ⟨m', d, v⟩ | ⟨S⟩ | ⟨⟩ | ⟨⟩) | x)⟩ <;>
    simp_all [SendOf, Lab.LiftM, Must.Lab.IsSend, Must.Lab.model?]

theorem SendOf.unique {a : Ev Q} {m m' : Comm} (h : a.SendOf m) (h' : a.SendOf m') : m = m' := by
  obtain ⟨d, v, hl⟩ := h.lab
  obtain ⟨d', v', hl'⟩ := h'.lab
  rw [hl] at hl'
  cases hl'
  rfl

variable [Membership Val Q]

/-- A send of the model of a matching send, to the same destination, whose value satisfies the
predicate of the receive, matches it. -/
theorem matches_of_kind {s s' e : Ev Q} {m : Comm} (hs : s.Matches e) (h1 : s'.SendOf m)
    (h2 : s.SendOf m) (hd : s'.dst? = s.dst?) (hv : s'.ValMatches e) : s'.Matches e := by
  rcases s with ⟨ts, is, (ls | as)⟩ <;> rcases e with ⟨te, ie, (le | ae)⟩ <;>
    simp only [Matches] at hs
  rcases s' with ⟨ts', is', (ls' | as')⟩
  · simp only [Matches]
    simp only [SendOf, Lab.LiftM, dst?, ValMatches] at h1 h2 hd hv
    rw [Must.Ev.matches_iff] at hs ⊢
    obtain ⟨-, heR, hsd, -, hsm⟩ := hs
    exact ⟨h1.1, heR, hd.trans hsd, hv, h1.2.trans (h2.2.symm.trans hsm)⟩
  · exact (h1 : False).elim

end Ev

/-! ### Orders on sends -/

namespace Graph

variable [DecidableEq Q] [Membership Val Q]

/-- Properties of an order on sends under which `ConsOrd so` satisfies the model interface. -/
structure OrdOK (so : Graph Q → Ev Q → Ev Q → Prop) : Prop where
  /-- contained in `porf` -/
  porf : ∀ G a b, so G a b → G.porf a b
  /-- relates sends of one model -/
  kind : ∀ G a b, so G a b → ∃ m, a.SendOf m ∧ b.SendOf m
  /-- a restriction adds no order -/
  restrict : ∀ G E a b, so (G.restrict E) a b → so G a b
  /-- an extension by a `porf`-sink adds no order between old events and none from the sink -/
  sink : ∀ (G G' : Graph Q) (e : Ev Q), G'.events = insert e G.events →
    (∀ a b, G'.porfStep a b → G.porfStep a b ∨ b = e) → (∀ b, ¬ G'.porfStep e b) →
    ∀ a b, so G' a b → a ≠ e ∧ (b ≠ e → so G a b)

variable {G G' : Graph Q} {e : Ev Q}

theorem porf_sink (hst : ∀ a b, G'.porfStep a b → G.porfStep a b ∨ b = e)
    (hst' : ∀ b, ¬ G'.porfStep e b) {a b : Ev Q} (h : G'.porf a b) :
    a ≠ e ∧ (b ≠ e → G.porf a b) := by
  refine ⟨?_, fun hb => (Maz.transGen_of_sink hst hst' h).resolve_right hb⟩
  rintro rfl
  obtain ⟨c, hc, -⟩ := TransGen.head'_iff.mp h
  exact hst' c hc

theorem po_sink (hev : G'.events = insert e G.events) (hst' : ∀ b, ¬ G'.porfStep e b)
    {a b : Ev Q} (h : G'.po a b) : a ≠ e ∧ (b ≠ e → G.po a b) := by
  refine ⟨?_, fun hb => ?_⟩
  · rintro rfl
    exact hst' b (Or.inl h)
  · obtain ⟨ha, hb', ht, hi⟩ := h
    have hae : a ≠ e := by
      rintro rfl
      exact hst' b (Or.inl ⟨ha, hb', ht, hi⟩)
    rw [hev, Finset.mem_insert] at ha hb'
    exact ⟨ha.resolve_left hae, hb'.resolve_left hb, ht, hi⟩

theorem po_restrict {E : Finset (Ev Q)} {a b : Ev Q} (h : (G.restrict E).po a b) : G.po a b :=
  ⟨(Finset.mem_inter.mp h.1).1, (Finset.mem_inter.mp h.2.1).1, h.2.2⟩

theorem ordOK_soP2P : OrdOK (Q := Q) (fun G => G.soP2P) where
  porf _ _ _ h := TransGen.single (Or.inl h.2.2)
  kind _ _ _ h := ⟨.p2p, h.1, h.2.1⟩
  restrict _ _ _ _ h := ⟨h.1, h.2.1, po_restrict h.2.2⟩
  sink _ _ _ hev _ hst' _ _ h :=
    ⟨(po_sink hev hst' h.2.2).1, fun hb => ⟨h.1, h.2.1, (po_sink hev hst' h.2.2).2 hb⟩⟩

theorem ordOK_soCD : OrdOK (Q := Q) (fun G => G.soCD) where
  porf _ _ _ h := h.2.2
  kind _ _ _ h := ⟨.cd, h.1, h.2.1⟩
  restrict G E _ _ h := ⟨h.1, h.2.1, porf_restrict_le E h.2.2⟩
  sink _ _ _ _ hst hst' _ _ h :=
    ⟨(porf_sink hst hst' h.2.2).1, fun hb => ⟨h.1, h.2.1, (porf_sink hst hst' h.2.2).2 hb⟩⟩

/-- The union of two such orders is one. -/
theorem OrdOK.or {so₁ so₂ : Graph Q → Ev Q → Ev Q → Prop} (h₁ : OrdOK so₁) (h₂ : OrdOK so₂) :
    OrdOK (fun G a b => so₁ G a b ∨ so₂ G a b) where
  porf G a b h := h.elim (h₁.porf G a b) (h₂.porf G a b)
  kind G a b h := h.elim (h₁.kind G a b) (h₂.kind G a b)
  restrict G E a b h := h.imp (h₁.restrict G E a b) (h₂.restrict G E a b)
  sink G G' e hev hst hst' a b h := by
    rcases h with h | h
    · exact ⟨(h₁.sink G G' e hev hst hst' a b h).1,
        fun hb => Or.inl ((h₁.sink G G' e hev hst hst' a b h).2 hb)⟩
    · exact ⟨(h₂.sink G G' e hev hst hst' a b h).1,
        fun hb => Or.inr ((h₂.sink G G' e hev hst hst' a b h).2 hb)⟩

theorem ordOK_soMix : OrdOK (Q := Q) (fun G => G.soMix) := ordOK_soP2P.or ordOK_soCD

theorem ordOK_soFifo : OrdOK (Q := Q) (fun G => G.soFifo) where
  porf _ _ _ h := by obtain ⟨_, -, -, h⟩ := h; exact h
  kind _ _ _ h := by obtain ⟨m, h1, h2, -⟩ := h; exact ⟨m, h1, h2⟩
  restrict G E _ _ h := by
    obtain ⟨m, h1, h2, h3⟩ := h
    exact ⟨m, h1, h2, porf_restrict_le E h3⟩
  sink _ _ _ _ hst hst' _ _ h := by
    obtain ⟨m, h1, h2, h3⟩ := h
    exact ⟨(porf_sink hst hst' h3).1, fun hb => ⟨m, h1, h2, (porf_sink hst hst' h3).2 hb⟩⟩

/-! ### Conditions (b), (c) under extensions -/

/-- An extension of `G` by a `porf`-sink `e` that reads no send keeps conditions (b), (c). -/
theorem bc_sink {so : Graph Q → Ev Q → Ev Q → Prop} (h : OrdOK so) (hG : G.Wf) (he : e ∉ G.events)
    (hev : G'.events = insert e G.events) (hrf : ∀ r, r ≠ e → G'.rf r = G.rf r)
    (hrfe : ∀ s, G'.rf e ≠ some (.snd s))
    (hst : ∀ a b, G'.porfStep a b → G.porfStep a b ∨ b = e) (hst' : ∀ b, ¬ G'.porfStep e b)
    (hB : G.CondB (so G)) (hC : G.CondC (so G)) : G'.CondB (so G') ∧ G'.CondC (so G') := by
  have hmem : ∀ {x : Ev Q}, x ∈ G'.events → x ≠ e → x ∈ G.events := fun hx hxe => by
    rw [hev, Finset.mem_insert] at hx
    exact hx.resolve_left hxe
  have hne : ∀ x ∈ G.events, x ≠ e := fun x hx h' => he (h' ▸ hx)
  have hrd : ∀ r s, G'.rf r = some (.snd s) → r ≠ e ∧ G.rf r = some (.snd s) := by
    intro r s hr
    have hre : r ≠ e := by rintro rfl; exact hrfe s hr
    exact ⟨hre, (hrf r hre) ▸ hr⟩
  refine ⟨fun s' hs' s hs r hr ⟨hso, hd, hr', hv⟩ => ?_,
    fun r hr q hq s' hs' s hs ⟨hpo, hq', hso, hd, hr', hv⟩ => ?_⟩
  · obtain ⟨hre, hrG⟩ := hrd r s hr'
    have hsG := hG.rf_mem r s hrG
    obtain ⟨hs'e, hso'⟩ := h.sink G G' e hev hst hst' s' s hso
    obtain ⟨hs'm, hs'S, hs'u⟩ := (mem_US _).mp hs'
    have hs'U : s' ∈ G.US := (mem_US _).mpr ⟨hmem hs'm hs'e, hs'S, fun q hq h' =>
      hs'u q (by rw [hev]; exact Finset.mem_insert_of_mem hq) (by rw [hrf q (hne q hq)]; exact h')⟩
    exact hB s' hs'U s hsG r (hmem hr hre) ⟨hso' (hne s hsG), hd, hrG, hv⟩
  · obtain ⟨hre, hrG⟩ := hrd r s hr'
    obtain ⟨hqe, hqG⟩ := hrd q s' hq'
    have hsG := hG.rf_mem r s hrG
    have hs'G := hG.rf_mem q s' hqG
    obtain ⟨-, hso'⟩ := h.sink G G' e hev hst hst' s' s hso
    obtain ⟨-, hpo'⟩ := po_sink hev hst' hpo
    exact hC r (hmem hr hre) q (hmem hq hqe) s' hs'G s hsG
      ⟨hpo' hqe, hqG, hso' (hne s hsG), hd, hrG, hv⟩

variable {src : Option (Src Q)} {msrc : Option (MSrc Q)} {out : Option Val}

/-- An addition reading no send keeps conditions (b), (c). -/
theorem bc_add_nosnd {so : Graph Q → Ev Q → Ev Q → Prop} (h : OrdOK so) (hG : G.Wf)
    (hidx : e.idx = G.cnt e.tid) (hsrc : ∀ s, src ≠ some (.snd s))
    (hmsrc : ∀ w, msrc = some (.w w) → w ∈ G.events)
    (hB : G.CondB (so G)) (hC : G.CondC (so G)) :
    (G.add e src msrc out).CondB (so (G.add e src msrc out)) ∧
      (G.add e src msrc out).CondC (so (G.add e src msrc out)) :=
  bc_sink h hG (hG.not_mem_of_idx_eq_cnt hidx) rfl
    (fun r hr => by rw [add_rf, Function.update_of_ne hr])
    (fun s h' => by rw [add_rf, Function.update_self] at h'; exact hsrc s h')
    (fun _ _ => hG.porfStep_add_cases hidx)
    (hG.not_porfStep_add_left hidx (fun s h' => (hsrc s h').elim) hmsrc) hB hC

theorem porfStep_addAt_iff {wp : MSrc Q} {a b : Ev Q} :
    (G.addAt e wp).porfStep a b ↔ (G.add e none none none).porfStep a b := Iff.rfl

/-- A placement of a fresh event anywhere in `co` keeps conditions (b), (c). -/
theorem bc_addAt {so : Graph Q → Ev Q → Ev Q → Prop} (h : OrdOK so) (hG : G.Wf)
    (hidx : e.idx = G.cnt e.tid) (wp : MSrc Q) (hB : G.CondB (so G)) (hC : G.CondC (so G)) :
    (G.addAt e wp).CondB (so (G.addAt e wp)) ∧ (G.addAt e wp).CondC (so (G.addAt e wp)) :=
  bc_sink h hG (hG.not_mem_of_idx_eq_cnt hidx) rfl
    (fun r hr => by show Function.update G.rf e none r = _; rw [Function.update_of_ne hr])
    (fun s h' => by
      change Function.update G.rf e none e = _ at h'
      rw [Function.update_self] at h'
      cases h')
    (fun _ _ h' => hG.porfStep_add_cases hidx (porfStep_addAt_iff.mp h'))
    (fun b h' => hG.not_porfStep_add_left (src := none) (msrc := none) (out := none) hidx
      (fun _ h => by cases h) (fun _ h => by cases h) b (porfStep_addAt_iff.mp h')) hB hC

/-! ### The clauses of the model interface for `ConsOrd so` -/

section Clauses

variable {so : Graph Q → Ev Q → Ev Q → Prop}

theorem ConsOrd.wf (hc : G.ConsOrd so) : G.Wf := hc.1.1

theorem consOrd_empty : (Graph.empty : Graph Q).ConsOrd so :=
  ⟨(Model.sc : Model Q).empty, fun s' hs' => by simp [Graph.US, Graph.empty] at hs',
    fun r hr => by simp [Graph.empty] at hr⟩

/-- Prefix-closedness: restriction to a causally closed set. -/
theorem ConsOrd.restrict (h : OrdOK so) (hc : G.ConsOrd so) {E : Finset (Ev Q)} (hE : G.Closed E) :
    (G.restrict E).ConsOrd so := by
  have hG := hc.wf
  refine ⟨(Model.sc : Model Q).prefixClosed G E hc.1 hE,
    fun s' hs' s hs r hr ⟨hso, hd, hr', hv⟩ => ?_,
    fun r hr q hq s' hs' s hs ⟨hrq, hq', hso, hd, hr', hv⟩ => ?_⟩
  · obtain ⟨hrG, hrE⟩ := restrict_rf_eq_some hr'
    obtain ⟨hs'm, hs'S, hs'u⟩ := (mem_US _).mp hs'
    have hs'G := (Finset.mem_inter.mp hs'm).1
    have hsG := (Finset.mem_inter.mp hs).1
    have hrGm := (Finset.mem_inter.mp hr).1
    have hso' := h.restrict G E s' s hso
    by_cases hU : s' ∈ G.US
    · exact hc.2.1 s' hU s hsG r hrGm ⟨hso', hd, hrG, hv⟩
    · obtain ⟨q, hqG, hq⟩ : ∃ q ∈ G.events, G.rf q = some (.snd s') := by
        by_contra hn
        push_neg at hn
        exact hU ((mem_US _).mpr ⟨hs'G, hs'S, hn⟩)
      have hqE : q ∉ E := fun hqE => hs'u q (Finset.mem_inter.mpr ⟨hqG, hqE⟩) (by
        simp only [restrict_rf, hqE, ↓reduceIte]; exact hq)
      have ht : q.tid = r.tid := by
        have h1 := (hG.rf_match q s' hq).dst
        have h2 := (hG.rf_match r s hrG).dst
        rw [hd, h2] at h1
        exact (Option.some.inj h1).symm
      have hqr : q ≠ r := fun h' => hqE (h' ▸ hrE)
      have hidx : q.idx ≠ r.idx := fun h' => hqr (hG.idx_inj q hqG r hrGm ht h')
      rcases Nat.lt_or_gt_of_ne hidx with hlt | hlt
      · have := (G.closed_iff_porf E).mp hE (TransGen.single (Or.inl ⟨hqG, hrGm, ht, hlt⟩)) hr
        exact hqE (Finset.mem_inter.mp this).2
      · exact hc.2.2 r hrGm q hqG s' hs'G s hsG ⟨⟨hrGm, hqG, ht.symm, hlt⟩, hq, hso', hd, hrG, hv⟩
  · obtain ⟨hrG, -⟩ := restrict_rf_eq_some hr'
    obtain ⟨hqG, -⟩ := restrict_rf_eq_some hq'
    exact hc.2.2 r (Finset.mem_inter.mp hr).1 q (Finset.mem_inter.mp hq).1 s'
      (Finset.mem_inter.mp hs').1 s (Finset.mem_inter.mp hs).1
      ⟨po_restrict hrq, hqG, h.restrict G E s' s hso, hd, hrG, hv⟩

/-- An addition reading no send, with an SC-consistent result, extends. -/
theorem ConsOrd.add_nosnd (h : OrdOK so) (hc : G.ConsOrd so) (hidx : e.idx = G.cnt e.tid)
    (hsc : Model.ConsSC (G.add e src msrc out)) (hsrc : ∀ s, src ≠ some (.snd s))
    (hmsrc : ∀ w, msrc = some (.w w) → w ∈ G.events) : (G.add e src msrc out).ConsOrd so :=
  ⟨hsc, bc_add_nosnd h hc.wf hidx hsrc hmsrc hc.2.1 hc.2.2⟩

theorem maxWrite_mem (hG : G.Wf) (x : Loc) : ∀ w, G.maxWrite x = .w w → w ∈ G.events := by
  intro w hw
  rw [maxWrite_eq_w] at hw
  exact hG.co_sub (List.mem_of_getLast? hw)

/-- A fresh blocking receive has a consistent source (a `porf`-minimal unread matching send), or
every matching send is read. -/
theorem ConsOrd.ext_recvB (h : OrdOK so) (hc : G.ConsOrd so) (hidx : e.idx = G.cnt e.tid)
    (hB : e.IsRecvB) :
    (∃ s ∈ G.S, (G.add e (some (.snd s)) none none).ConsOrd so) ∨
      (∀ s ∈ G.S, s.Matches e → ∃ r ∈ G.events, G.rf r = some (.snd s)) := by
  classical
  have hG := hc.wf
  by_cases hex : ∃ s ∈ G.US, s.Matches e
  · obtain ⟨s, hsF, hmin⟩ := Must.exists_min_of_strict (G.US.filter (fun s => s.Matches e))
      G.porf (fun a _ => hG.porf_irrefl a) (fun _ _ _ _ _ _ h1 h2 => TransGen.trans h1 h2)
      (by obtain ⟨s, hs, hm⟩ := hex; exact ⟨s, Finset.mem_filter.mpr ⟨hs, hm⟩⟩)
    obtain ⟨hsU, hsm⟩ := Finset.mem_filter.mp hsF
    have he := hG.not_mem_of_idx_eq_cnt hidx
    have hne : ∀ x ∈ G.events, x ≠ e := fun x hx h' => he (h' ▸ hx)
    have hsG : s ∈ G.events := ((mem_US _).mp hsU).1
    have hst := fun a b => hG.porfStep_add_cases (src := some (.snd s)) (msrc := none)
      (out := none) hidx (a := a) (b := b)
    have hst' := hG.not_porfStep_add_left (src := some (.snd s)) (msrc := none) (out := none) hidx
      (fun s' h' => by cases h'; exact hsG) (fun _ h' => by cases h')
    refine Or.inl ⟨s, (mem_S _).mpr ⟨hsG, ((mem_US _).mp hsU).2.1⟩, ?_, ?_, ?_⟩
    · exact Model.ext_aux hc.1 hidx (by simp [hB.isRecv]) (by simp)
        (fun s' h' => by cases h'; exact ⟨hsU, hsm⟩) (Or.inl rfl)
        (by simpa using fun h => Ev.IsRead.not_liftM h hB) (by simp [hB.isRecv.not_isND])
        (by simp)
    · intro s₁ hs₁ s₂ hs₂ r hr ⟨hso, hd, hr', hv⟩
      obtain ⟨hs₁e, hso'⟩ := h.sink G _ e rfl hst hst' s₁ s₂ hso
      have hs₁G := mem_of_mem_add ((mem_US _).mp hs₁).1 hs₁e
      have hs₁U := mem_US_of_add he hs₁ hs₁G
      by_cases hre : r = e
      · subst hre
        rw [add_rf, Function.update_self] at hr'
        cases hr'
        have hso₂ := hso' (hne s hsG)
        obtain ⟨m, h1, h2⟩ := h.kind G s₁ s hso₂
        exact hmin s₁ (Finset.mem_filter.mpr ⟨hs₁U, Ev.matches_of_kind hsm h1 h2 hd hv⟩)
          (h.porf G s₁ s hso₂)
      · rw [add_rf, Function.update_of_ne hre] at hr'
        have hs₂G := hG.rf_mem r s₂ hr'
        exact hc.2.1 s₁ hs₁U s₂ hs₂G r (mem_of_mem_add hr hre) ⟨hso' (hne s₂ hs₂G), hd, hr', hv⟩
    · intro r hr q hq s₁ hs₁ s₂ hs₂ ⟨hpo, hq', hso, hd, hr', hv⟩
      have hre : r ≠ e := by
        rintro rfl
        exact hG.not_po_add_fresh hidx q hpo
      rw [add_rf, Function.update_of_ne hre] at hr'
      have hs₂G := hG.rf_mem r s₂ hr'
      have hrG := mem_of_mem_add hr hre
      obtain ⟨-, hso'⟩ := h.sink G _ e rfl hst hst' s₁ s₂ hso
      by_cases hqe : q = e
      · subst hqe
        rw [add_rf, Function.update_self] at hq'
        cases hq'
        exact hc.2.1 s hsU s₂ hs₂G r hrG ⟨hso' (hne s₂ hs₂G), hd, hr', hv⟩
      · rw [add_rf, Function.update_of_ne hqe] at hq'
        exact hc.2.2 r hrG q (mem_of_mem_add hq hqe) s₁ (hG.rf_mem q s₁ hq') s₂ hs₂G
          ⟨po_add_of_ne hpo hre hqe, hq', hso' (hne s₂ hs₂G), hd, hr', hv⟩
  · refine Or.inr fun s hs hm => ?_
    by_contra hn
    push_neg at hn
    exact hex ⟨s, (mem_US _).mpr ⟨((mem_S _).mp hs).1, ((mem_S _).mp hs).2, hn⟩, hm⟩

/-- A placement of a fresh event anywhere in `co` with an SC-consistent result extends. -/
theorem ConsOrd.addAt (h : OrdOK so) (hc : G.ConsOrd so) (hidx : e.idx = G.cnt e.tid)
    {wp : MSrc Q} (hsc : Model.ConsSC (G.addAt e wp)) : (G.addAt e wp).ConsOrd so :=
  ⟨hsc, bc_addAt h hc.wf hidx wp hc.2.1 hc.2.2⟩

end Clauses

/-! ### `ConsMix` as `ConsOrd soMix` -/

theorem condB_or {so₁ so₂ : Ev Q → Ev Q → Prop} :
    G.CondB (fun a b => so₁ a b ∨ so₂ a b) ↔ G.CondB so₁ ∧ G.CondB so₂ := by
  constructor
  · intro h
    exact ⟨fun s' hs' s hs r hr ⟨h1, h2, h3, h4⟩ => h s' hs' s hs r hr ⟨Or.inl h1, h2, h3, h4⟩,
      fun s' hs' s hs r hr ⟨h1, h2, h3, h4⟩ => h s' hs' s hs r hr ⟨Or.inr h1, h2, h3, h4⟩⟩
  · rintro ⟨h₁, h₂⟩ s' hs' s hs r hr ⟨h1 | h1, h2, h3, h4⟩
    · exact h₁ s' hs' s hs r hr ⟨h1, h2, h3, h4⟩
    · exact h₂ s' hs' s hs r hr ⟨h1, h2, h3, h4⟩

theorem condC_or {so₁ so₂ : Ev Q → Ev Q → Prop} :
    G.CondC (fun a b => so₁ a b ∨ so₂ a b) ↔ G.CondC so₁ ∧ G.CondC so₂ := by
  constructor
  · intro h
    exact ⟨fun r hr q hq s' hs' s hs ⟨h0, h1, h2, h3, h4, h5⟩ =>
        h r hr q hq s' hs' s hs ⟨h0, h1, Or.inl h2, h3, h4, h5⟩,
      fun r hr q hq s' hs' s hs ⟨h0, h1, h2, h3, h4, h5⟩ =>
        h r hr q hq s' hs' s hs ⟨h0, h1, Or.inr h2, h3, h4, h5⟩⟩
  · rintro ⟨h₁, h₂⟩ r hr q hq s' hs' s hs ⟨h0, h1, h2 | h2, h3, h4, h5⟩
    · exact h₁ r hr q hq s' hs' s hs ⟨h0, h1, h2, h3, h4, h5⟩
    · exact h₂ r hr q hq s' hs' s hs ⟨h0, h1, h2, h3, h4, h5⟩

theorem consMix_iff_ord : G.ConsMix ↔ G.ConsOrd (fun G => G.soMix) := by
  unfold ConsMix ConsOrd P2P CD soMix
  rw [condB_or, condC_or]
  constructor
  · rintro ⟨h0, ⟨h1, h2⟩, h3, h4⟩
    exact ⟨h0, ⟨h1, h3⟩, h2, h4⟩
  · rintro ⟨h0, ⟨h1, h3⟩, h2, h4⟩
    exact ⟨h0, ⟨h1, h2⟩, h3, h4⟩

/-- Conditions (b), (c) depend only on the order between events of the graph. -/
theorem condB_congr {so₁ so₂ : Ev Q → Ev Q → Prop}
    (h : ∀ a ∈ G.events, ∀ b ∈ G.events, so₁ a b ↔ so₂ a b) : G.CondB so₁ ↔ G.CondB so₂ :=
  ⟨fun hB s' hs' s hs r hr ⟨h1, h2, h3, h4⟩ =>
      hB s' hs' s hs r hr ⟨(h s' ((mem_US _).mp hs').1 s hs).mpr h1, h2, h3, h4⟩,
    fun hB s' hs' s hs r hr ⟨h1, h2, h3, h4⟩ =>
      hB s' hs' s hs r hr ⟨(h s' ((mem_US _).mp hs').1 s hs).mp h1, h2, h3, h4⟩⟩

theorem condC_congr {so₁ so₂ : Ev Q → Ev Q → Prop}
    (h : ∀ a ∈ G.events, ∀ b ∈ G.events, so₁ a b ↔ so₂ a b) : G.CondC so₁ ↔ G.CondC so₂ :=
  ⟨fun hC r hr q hq s' hs' s hs ⟨h0, h1, h2, h3, h4, h5⟩ =>
      hC r hr q hq s' hs' s hs ⟨h0, h1, (h s' hs' s hs).mpr h2, h3, h4, h5⟩,
    fun hC r hr q hq s' hs' s hs ⟨h0, h1, h2, h3, h4, h5⟩ =>
      hC r hr q hq s' hs' s hs ⟨h0, h1, (h s' hs' s hs).mp h2, h3, h4, h5⟩⟩

end Graph

/-! ### The models -/

variable [DecidableEq Q] [Membership Val Q]

/-- **The model of an order on sends**: SC with conditions (b), (c) for `so`. -/
def Model.ofOrd (so : Graph Q → Ev Q → Ev Q → Prop) (h : Graph.OrdOK so) : Model Q where
  cons := fun G => G.ConsOrd so
  wf := fun _ hc => hc.wf
  empty := Graph.consOrd_empty
  prefixClosed := fun _ _ hc hE => hc.restrict h hE
  ext_send := fun G e hc hidx hS => hc.add_nosnd h hidx
    ((Model.sc : Model Q).ext_send G e hc.1 hidx hS) (fun _ h' => by cases h') (fun _ h' => by cases h')
  ext_loc := fun G e hc hidx hL => hc.add_nosnd h hidx
    ((Model.sc : Model Q).ext_loc G e hc.1 hidx hL) (fun _ h' => by cases h') (fun _ h' => by cases h')
  ext_nd := fun G e v hc hidx hN hv => hc.add_nosnd h hidx
    ((Model.sc : Model Q).ext_nd G e v hc.1 hidx hN hv) (fun _ h' => by cases h')
    (fun _ h' => by cases h')
  ext_bot := fun G e hc hidx hNB => hc.add_nosnd h hidx
    ((Model.sc : Model Q).ext_bot G e hc.1 hidx hNB) (fun _ h' => by cases h')
    (fun _ h' => by cases h')
  ext_recvB := fun _ _ hc hidx hB => hc.ext_recvB h hidx hB
  ext_read := fun G e x hc hidx hx => hc.add_nosnd h hidx
    ((Model.sc : Model Q).ext_read G e x hc.1 hidx hx) (fun _ h' => by cases h')
    (fun w h' => Graph.maxWrite_mem hc.wf x w (Option.some.inj h'))
  ext_write := fun G e x hc hidx hx => hc.add_nosnd h hidx
    ((Model.sc : Model Q).ext_write G e x hc.1 hidx hx) (fun _ h' => by cases h')
    (fun _ h' => by cases h')

/-- **SC with ordered messages per model is a model**: `asyn` and `mbox` unordered, `p2p` FIFO
per sender and destination, `cd` causally ordered. -/
def Model.mix : Model Q where
  cons := Graph.ConsMix
  wf := fun _ hc => hc.1.1
  empty := Graph.consMix_iff_ord.mpr (Model.ofOrd _ Graph.ordOK_soMix).empty
  prefixClosed := fun G E hc hE => Graph.consMix_iff_ord.mpr
    ((Model.ofOrd _ Graph.ordOK_soMix).prefixClosed G E (Graph.consMix_iff_ord.mp hc) hE)
  ext_send := fun G e hc hidx hS => Graph.consMix_iff_ord.mpr
    ((Model.ofOrd _ Graph.ordOK_soMix).ext_send G e (Graph.consMix_iff_ord.mp hc) hidx hS)
  ext_loc := fun G e hc hidx hL => Graph.consMix_iff_ord.mpr
    ((Model.ofOrd _ Graph.ordOK_soMix).ext_loc G e (Graph.consMix_iff_ord.mp hc) hidx hL)
  ext_nd := fun G e v hc hidx hN hv => Graph.consMix_iff_ord.mpr
    ((Model.ofOrd _ Graph.ordOK_soMix).ext_nd G e v (Graph.consMix_iff_ord.mp hc) hidx hN hv)
  ext_bot := fun G e hc hidx hNB => Graph.consMix_iff_ord.mpr
    ((Model.ofOrd _ Graph.ordOK_soMix).ext_bot G e (Graph.consMix_iff_ord.mp hc) hidx hNB)
  ext_recvB := fun G e hc hidx hB => by
    rcases (Model.ofOrd _ Graph.ordOK_soMix).ext_recvB G e (Graph.consMix_iff_ord.mp hc) hidx hB
      with ⟨s, hs, h⟩ | h
    · exact Or.inl ⟨s, hs, Graph.consMix_iff_ord.mpr h⟩
    · exact Or.inr h
  ext_read := fun G e x hc hidx hx => Graph.consMix_iff_ord.mpr
    ((Model.ofOrd _ Graph.ordOK_soMix).ext_read G e x (Graph.consMix_iff_ord.mp hc) hidx hx)
  ext_write := fun G e x hc hidx hx => Graph.consMix_iff_ord.mpr
    ((Model.ofOrd _ Graph.ordOK_soMix).ext_write G e x (Graph.consMix_iff_ord.mp hc) hidx hx)

/-- **SC with every model causally ordered is a model.** -/
def Model.fifo : Model Q := Model.ofOrd (fun G => G.soFifo) Graph.ordOK_soFifo

theorem Model.mix_cons_sc {G : Graph Q} (h : (Model.mix : Model Q).cons G) :
    (Model.sc : Model Q).cons G := h.1

/-- A placement of a fresh event anywhere in `co` with an SC-consistent result keeps `ConsMix`. -/
theorem Graph.ConsMix.addAt {G : Graph Q} {e : Ev Q} (hc : G.ConsMix) (hidx : e.idx = G.cnt e.tid)
    {wp : MSrc Q} (hsc : Model.ConsSC (G.addAt e wp)) : (G.addAt e wp).ConsMix :=
  Graph.consMix_iff_ord.mpr ((Graph.consMix_iff_ord.mp hc).addAt Graph.ordOK_soMix hidx hsc)

/-! ### The bridge to Must -/

section Bridge

variable {G : Must.Graph Q}

theorem condB_ofMust_iff_of {so' : Ev Q → Ev Q → Prop} {so : Must.Ev Q → Must.Ev Q → Prop}
    (hso : ∀ a b, so' (Ev.ofMust a) (Ev.ofMust b) ↔ so a b) :
    (Graph.ofMust G).CondB so' ↔ G.CondB so := by
  constructor
  · intro h s' hs' s hs r hr ⟨h1, h2, h3, h4⟩
    exact h (Ev.ofMust s') ((mem_US_ofMust_iff s').mpr hs') (Ev.ofMust s)
      ((Graph.mem_ofMust_events s).mpr hs) (Ev.ofMust r) ((Graph.mem_ofMust_events r).mpr hr)
      ⟨(hso s' s).mpr h1, h2, (rf_ofMust_snd_iff r s).mpr h3, h4⟩
  · intro h x' hx' x hx y hy ⟨h1, h2, h3, h4⟩
    obtain ⟨s', -, rfl⟩ := Graph.exists_of_mem_ofMust ((Graph.mem_US _).mp hx').1
    obtain ⟨s, hsG, rfl⟩ := Graph.exists_of_mem_ofMust hx
    obtain ⟨r, hrG, rfl⟩ := Graph.exists_of_mem_ofMust hy
    exact h s' ((mem_US_ofMust_iff s').mp hx') s hsG r hrG
      ⟨(hso s' s).mp h1, h2, (rf_ofMust_snd_iff r s).mp h3, h4⟩

theorem condC_ofMust_iff_of {so' : Ev Q → Ev Q → Prop} {so : Must.Ev Q → Must.Ev Q → Prop}
    (hso : ∀ a b, so' (Ev.ofMust a) (Ev.ofMust b) ↔ so a b) :
    (Graph.ofMust G).CondC so' ↔ G.CondC so := by
  constructor
  · intro h r hr q hq s' hs' s hs ⟨h0, h1, h2, h3, h4, h5⟩
    exact h (Ev.ofMust r) ((Graph.mem_ofMust_events r).mpr hr) (Ev.ofMust q)
      ((Graph.mem_ofMust_events q).mpr hq) (Ev.ofMust s') ((Graph.mem_ofMust_events s').mpr hs')
      (Ev.ofMust s) ((Graph.mem_ofMust_events s).mpr hs)
      ⟨(Graph.po_ofMust_iff r q).mpr h0, (rf_ofMust_snd_iff q s').mpr h1,
        (hso s' s).mpr h2, h3, (rf_ofMust_snd_iff r s).mpr h4, h5⟩
  · intro h y hy z hz x' hx' x hx ⟨h0, h1, h2, h3, h4, h5⟩
    obtain ⟨r, hrG, rfl⟩ := Graph.exists_of_mem_ofMust hy
    obtain ⟨q, hqG, rfl⟩ := Graph.exists_of_mem_ofMust hz
    obtain ⟨s', hs'G, rfl⟩ := Graph.exists_of_mem_ofMust hx'
    obtain ⟨s, hsG, rfl⟩ := Graph.exists_of_mem_ofMust hx
    exact h r hrG q hqG s' hs'G s hsG
      ⟨(Graph.po_ofMust_iff r q).mp h0, (rf_ofMust_snd_iff q s').mp h1,
        (hso s' s).mp h2, h3, (rf_ofMust_snd_iff r s).mp h4, h5⟩

theorem soCD_ofMust_iff (a b : Must.Ev Q) :
    (Graph.ofMust G).soCD (Ev.ofMust a) (Ev.ofMust b) ↔ G.soCD a b := by
  unfold Graph.soCD Must.Graph.soCD
  rw [Graph.porf_ofMust_iff]
  exact Iff.rfl

/-- **The bridge**: on an embedded Must graph (no memory events, so `porf` is Must's `porf`),
`ConsMix` is Must's `ConsOf` for the models `p2p` and `cd`: well-formedness, (b), (c) for
`[S^p2p]; po; [S^p2p]` and for `[S^cd]; porf; [S^cd]`, no condition on `asyn` and `mbox`. -/
theorem consMix_ofMust_iff :
    (Graph.ofMust G).ConsMix ↔ G.ConsOf (fun m => m = .p2p ∨ m = .cd) := by
  unfold Must.Graph.ConsOf Graph.ConsMix Graph.P2P Graph.CD Must.Graph.BC
  rw [consSC_ofMust_iff, condB_ofMust_iff, condC_ofMust_iff, condB_ofMust_iff_of soCD_ofMust_iff,
    condC_ofMust_iff_of soCD_ofMust_iff]
  simp

/-- Without mailbox sends, `ConsMix` of an embedded Must graph is Must's `Model.comb`
consistency. -/
theorem consMix_ofMust_iff_comb (h : ∀ a ∈ G.events, ¬ a.SendOf .mbox) :
    (Graph.ofMust G).ConsMix ↔ (Must.Model.comb (Q := Q)).cons G := by
  show _ ↔ G.ConsOf (fun _ => True)
  rw [consMix_ofMust_iff]
  unfold Must.Graph.ConsOf
  constructor
  · rintro ⟨h0, h1, h2, -⟩
    refine ⟨h0, fun _ => h1 (Or.inl rfl), fun _ => h2 (Or.inr rfl), fun _ =>
      ⟨fun _ _ => False, ⟨fun _ _ h' => h', fun _ _ _ _ _ _ h' => h'.elim,
        fun a _ ha _ _ => (h a ha.1 ha.2).elim, fun a _ ha _ _ => (h a ha.1 ha.2).elim⟩,
        fun _ _ _ _ _ _ ⟨h', _⟩ => h'.2.2, fun _ _ _ _ _ _ _ _ ⟨_, _, h', _⟩ => h'.2.2⟩⟩
  · rintro ⟨h0, h1, h2, -⟩
    exact ⟨h0, fun _ => h1 trivial, fun _ => h2 trivial, fun h' => by
      rcases h' with h' | h' <;> cases h'⟩

end Bridge

/-! ### Conservativity -/

section Cons

/-- The program emits no send of the model `m`. -/
def Program.NoSendOf (P : Program Q) (m : Comm) : Prop :=
  ∀ t u d v, P.step t u ≠ some (.msg (.send m d v))

theorem Program.NoSendOf.not_nextEv {P : Program Q} {m : Comm} (hP : P.NoSendOf m) {G : Graph Q}
    {t : Tid} {e : Ev Q} (h : P.nextEv G t = some e) : ¬ e.SendOf m := by
  intro hs
  unfold Program.nextEv at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨d, v, hd⟩ := hs.lab
  exact hP _ _ d v (hl.trans (congrArg some hd))

theorem Program.NoSendOf.not_exec {P : Program Q} {m : Comm} (hP : P.NoSendOf m) {G : Graph Q}
    (hE : P.Exec G) : ∀ a ∈ G.events, ¬ a.SendOf m := by
  intro a ha hs
  obtain ⟨d, v, hd⟩ := hs.lab
  exact hP _ _ d v ((hE a ha).trans (congrArg some hd))

section Congr

variable {M₁ M₂ : Model Q} (A : Ev Q → Prop)

theorem usable_congr (hcons : ∀ H : Graph Q, (∀ a ∈ H.events, A a) → (M₁.cons H ↔ M₂.cons H))
    {G : Graph Q} (hG : ∀ a ∈ G.events, A a) {e : Ev Q} (he : A e) :
    M₁.Usable G e ↔ M₂.Usable G e := by
  unfold Model.Usable
  refine or_congr Iff.rfl (exists_congr fun s => and_congr_right fun _ => hcons _ fun a ha => ?_)
  rw [Graph.add_events, Finset.mem_insert] at ha
  rcases ha with rfl | ha
  · exact he
  · exact hG a ha

theorem nextP_congr (hcons : ∀ H : Graph Q, (∀ a ∈ H.events, A a) → (M₁.cons H ↔ M₂.cons H))
    {P : Program Q} (hnext : ∀ (G : Graph Q) t e, P.nextEv G t = some e → A e) {G : Graph Q}
    (hG : ∀ a ∈ G.events, A a) : M₁.nextP P G = M₂.nextP P G := by
  unfold Model.nextP Model.availM
  congr 1
  apply List.filterMap_congr
  intro t _
  cases hn : P.nextEv G t with
  | none => rfl
  | some e =>
    have h := usable_congr A hcons hG (hnext G t e hn)
    by_cases hu : M₂.Usable G e
    · simp [Option.filter, hu, h.mpr hu]
    · simp [Option.filter, hu, mt h.mp hu]

theorem tieOf_congr (hcons : ∀ H : Graph Q, (∀ a ∈ H.events, A a) → (M₁.cons H ↔ M₂.cons H))
    (T : Sel Q) {X : Graph Q} {e : Ev Q} (hX : ∀ a ∈ X.events, A a) (he : A e) :
    tieOf M₁ T X e = tieOf M₂ T X e := by
  unfold tieOf Sel.pick Graph.cands
  congr 3
  apply Finset.filter_congr
  intro s _
  rw [consC_iff, consC_iff]
  refine hcons _ fun a ha => ?_
  rw [Graph.add_events, Finset.mem_insert] at ha
  rcases ha with rfl | ha
  · exact he
  · exact hX a ha

/-- **Models that agree on the graphs of a program have the same search**: if `A` holds for
every event the program can produce, and the two consistency predicates agree on graphs whose
events satisfy `A`, the two searches reach the same configurations, for every selection. -/
theorem reachX_congr (T : Sel Q) {P : Program Q}
    (hcons : ∀ H : Graph Q, (∀ a ∈ H.events, A a) → (M₁.cons H ↔ M₂.cons H))
    (hnext : ∀ (G : Graph Q) t e, P.nextEv G t = some e → A e)
    (hexec : ∀ G : Graph Q, P.Exec G → ∀ a ∈ G.events, A a) {c : Config Q} :
    ReachX M₁ (tieOf M₁ T) P c ↔ ReachX M₂ (tieOf M₂ T) P c := by
  have hstep : ∀ {M₁ M₂ : Model Q} {c d : Config Q},
      (∀ H : Graph Q, (∀ a ∈ H.events, A a) → (M₁.cons H ↔ M₂.cons H)) → P.Exec c.G →
      StepX M₁ (tieOf M₁ T) P c d → StepX M₂ (tieOf M₂ T) P c d := by
    intro M₁ M₂ c d hc hE hs
    have hA := hexec _ hE
    exact stepN_congr A (nextP_congr A hc hnext hA) hc
      (fun X x hX hx => tieOf_congr A hc T hX hx) hA
      (fun e he => by
        obtain ⟨t, ht⟩ := Model.exists_nextEv_of_nextP he
        exact hnext _ t e ht) hs
  constructor
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail hr hs ih => exact ih.tail (hstep hcons (ReachX.sound hr).exec hs)
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail hr hs ih =>
      exact ih.tail (hstep (fun H hH => (hcons H hH).symm) (ReachX.sound hr).exec hs)

end Congr

theorem bc_of_none {G : Graph Q} {so : Ev Q → Ev Q → Prop}
    (h : ∀ a ∈ G.events, ∀ b ∈ G.events, ¬ so a b) : G.CondB so ∧ G.CondC so :=
  ⟨fun s' hs' s hs _ _ hx => h s' ((Graph.mem_US _).mp hs').1 s hs hx.1,
    fun _ _ _ _ s' hs' s hs hx => h s' hs' s hs hx.2.2.1⟩

/-- Without `p2p` and `cd` sends, `ConsMix` is `ConsSC`. -/
theorem consMix_iff_sc {G : Graph Q} (h : ∀ a ∈ G.events, ¬ a.SendOf .p2p ∧ ¬ a.SendOf .cd) :
    G.ConsMix ↔ Model.ConsSC G :=
  ⟨fun h' => h'.1, fun h' => ⟨h', bc_of_none fun a ha _ _ hab => (h a ha).1 hab.1,
    bc_of_none fun a ha _ _ hab => (h a ha).2 hab.1⟩⟩

/-- Without `cd` sends, `ConsMix` is `ConsP2P`. -/
theorem consMix_iff_p2p {G : Graph Q} (h : ∀ a ∈ G.events, ¬ a.SendOf .cd) :
    G.ConsMix ↔ G.ConsP2P :=
  ⟨fun h' => ⟨h'.1, h'.2.1⟩, fun h' => ⟨h'.1, h'.2, bc_of_none fun a ha _ _ hab => h a ha hab.1⟩⟩

/-- With `cd` sends only, `ConsMix` is `ConsFifo`. -/
theorem consMix_iff_fifo {G : Graph Q}
    (h : ∀ a ∈ G.events, ¬ a.SendOf .asyn ∧ ¬ a.SendOf .p2p ∧ ¬ a.SendOf .mbox) :
    G.ConsMix ↔ G.ConsFifo := by
  have hso : ∀ a ∈ G.events, ∀ b ∈ G.events, G.soMix a b ↔ G.soFifo a b := by
    intro a ha b _
    constructor
    · rintro (hab | hab)
      · exact ((h a ha).2.1 hab.1).elim
      · exact ⟨.cd, hab⟩
    · rintro ⟨m, h1, h2, h3⟩
      cases m with
      | asyn => exact ((h a ha).1 h1).elim
      | p2p => exact ((h a ha).2.1 h1).elim
      | cd => exact Or.inr ⟨h1, h2, h3⟩
      | mbox => exact ((h a ha).2.2 h1).elim
  rw [Graph.consMix_iff_ord]
  unfold Graph.ConsFifo Graph.ConsOrd
  rw [Graph.condB_congr hso, Graph.condC_congr hso]

/-- **Conservativity over SC**: for a program without `p2p` and `cd` sends (only `asyn` and
`mbox` sends), the search of `Model.mix` reaches exactly the configurations of the search of
`Model.sc`, for every selection. -/
theorem reachX_mix_iff_sc (T : Sel Q) {P : Program Q} (hp : P.NoSendOf .p2p)
    (hc : P.NoSendOf .cd) {c : Config Q} :
    ReachX Model.mix (tieOf Model.mix T) P c ↔ ReachX Model.sc (tieOf Model.sc T) P c :=
  reachX_congr (fun a => ¬ a.SendOf .p2p ∧ ¬ a.SendOf .cd) T (fun _ hH => consMix_iff_sc hH)
    (fun _ _ _ h => ⟨hp.not_nextEv h, hc.not_nextEv h⟩)
    (fun _ hE a ha => ⟨hp.not_exec hE a ha, hc.not_exec hE a ha⟩)

/-- **Conservativity over the program-order model**: for a program without `cd` sends, the
search of `Model.mix` reaches exactly the configurations of the search of `Model.p2p`. -/
theorem reachX_mix_iff_p2p (T : Sel Q) {P : Program Q} (hc : P.NoSendOf .cd) {c : Config Q} :
    ReachX Model.mix (tieOf Model.mix T) P c ↔ ReachX Model.p2p (tieOf Model.p2p T) P c :=
  reachX_congr (fun a => ¬ a.SendOf .cd) T (fun _ hH => consMix_iff_p2p hH)
    (fun _ _ _ h => hc.not_nextEv h) (fun _ hE => hc.not_exec hE)

/-- **Conservativity over the causally ordered model**: for a program whose sends are all `cd`
sends, the search of `Model.mix` reaches exactly the configurations of the search of
`Model.fifo`. -/
theorem reachX_mix_iff_fifo (T : Sel Q) {P : Program Q} (ha : P.NoSendOf .asyn)
    (hp : P.NoSendOf .p2p) (hm : P.NoSendOf .mbox) {c : Config Q} :
    ReachX Model.mix (tieOf Model.mix T) P c ↔ ReachX Model.fifo (tieOf Model.fifo T) P c :=
  reachX_congr (fun a => ¬ a.SendOf .asyn ∧ ¬ a.SendOf .p2p ∧ ¬ a.SendOf .mbox) T
    (fun _ hH => consMix_iff_fifo hH)
    (fun _ _ _ h => ⟨ha.not_nextEv h, hp.not_nextEv h, hm.not_nextEv h⟩)
    (fun _ hE a h' => ⟨ha.not_exec hE a h', hp.not_exec hE a h', hm.not_exec hE a h'⟩)

end Cons

end Mixed.Pf
