import Mazurkiewicz.Mixed.Proof.P2PDefs
import Mazurkiewicz.Mixed.Proof.Bridge

/-!
# Mixed with point-to-point messages: the model

* The clauses of the model interface for `ConsP2P`, and `Model.p2p : Model Q`.
  - `P2P.add_nosnd`: an addition whose new event reads no send keeps the `p2p` conditions (the
    new event is `po`-last and nobody reads it); this gives the clauses of sends, block and
    error events, ND events, `⊥`-receives, reads and writes, with the SC clauses of `Model.sc`.
  - `ConsP2P.ext_recvB`: among the unread sends matching a fresh blocking receive, one with the
    least index is a consistent source. An unread matching send of its channel before it would
    have a smaller index; a new instance of condition (c) is an instance of (b) in the old graph.
  - `ConsP2P.restrict`: restriction to a causally closed set (Must's `Wf.bc_restrict`): a send
    made unread by the restriction was read by a removed receive `q` of the thread of the kept
    reader `r`; `q po r` puts `q` in the closed set, `r po q` is an instance of (c).
* `consP2P_ofMust_iff`: on an embedded Must graph, `ConsP2P` is Must's `Model.p2p` consistency.
* Conservativity: without point-to-point sends `ConsP2P` is `ConsSC` (`consP2P_iff_sc`), and for a
  program without point-to-point sends the two searches reach the same configurations
  (`reachX_p2p_iff_sc`), through a congruence of `StepN` (`stepN_congr`): models, ties and
  schedulers that agree on the graphs built from the events of the configuration and its next
  event have the same steps.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation

variable {Q : Type}

/-! ### Events -/

namespace Ev

theorem SendOf.isSend {a : Ev Q} {m : Comm} (h : a.SendOf m) : a.IsSend :=
  liftM_imp (fun _ h => h.1) h

theorem SendOf.not_isRecv {a : Ev Q} {m : Comm} (h : a.SendOf m) : ¬ a.IsRecv :=
  h.isSend.not_isRecv

theorem SendOf.p2p_lab {a : Ev Q} (h : a.SendOf .p2p) : ∃ d v, a.lab = .msg (.send .p2p d v) := by
  rcases a with ⟨t, i, ((⟨ra, vals⟩ | ⟨m, d, v⟩ | ⟨S⟩ | ⟨⟩ | ⟨⟩) | x)⟩ <;>
    simp_all [SendOf, Lab.LiftM, Must.Lab.IsSend, Must.Lab.model?]

variable [Membership Val Q]

/-- The destination of a matching send is the thread of the receive. -/
theorem Matches.dst {s r : Ev Q} (h : s.Matches r) : s.dst? = some r.tid := by
  rcases s with ⟨ts, is, (ls | as)⟩ <;> rcases r with ⟨tr, ir, (lr | ar)⟩ <;>
    simp only [Matches] at h
  exact Must.Ev.Matches.dst? h

/-- A `p2p` send of the channel of a matching `p2p` send whose value satisfies the predicate of
the receive matches it. -/
theorem matches_of_p2p {s s' e : Ev Q} (hs : s.Matches e) (h1 : s'.SendOf .p2p)
    (h2 : s.SendOf .p2p) (hd : s'.dst? = s.dst?) (hv : s'.ValMatches e) : s'.Matches e := by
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

/-! ### The clauses of the model interface -/

namespace Graph

variable [DecidableEq Q] [Membership Val Q] {G : Graph Q} {e : Ev Q} {src : Option (Src Q)}
  {msrc : Option (MSrc Q)} {out : Option Val}

theorem po_add_of_ne {a b : Ev Q} (h : (G.add e src msrc out).po a b) (ha : a ≠ e) (hb : b ≠ e) :
    G.po a b := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [add_events, Finset.mem_insert] at h1 h2
  exact ⟨h1.resolve_left ha, h2.resolve_left hb, h3, h4⟩

theorem Wf.not_po_add_fresh (hG : G.Wf) (hidx : e.idx = G.cnt e.tid) (b : Ev Q) :
    ¬ (G.add e src msrc out).po e b := by
  rintro ⟨-, hb, ht, hi⟩
  rw [add_events, Finset.mem_insert] at hb
  rcases hb with rfl | hb
  · exact lt_irrefl _ hi
  · have := hG.idx_lt_of_idx_eq_cnt hidx hb ht.symm
    omega

theorem mem_US_of_add (he : e ∉ G.events) {s : Ev Q} (hs : s ∈ (G.add e src msrc out).US)
    (hsG : s ∈ G.events) : s ∈ G.US := by
  rw [mem_US] at hs ⊢
  refine ⟨hsG, hs.2.1, fun r hr => ?_⟩
  have hre : r ≠ e := fun h => he (h ▸ hr)
  have := hs.2.2 r (Finset.mem_insert_of_mem hr)
  rwa [add_rf, Function.update_of_ne hre] at this

theorem mem_of_mem_add {a : Ev Q} (ha : a ∈ (G.add e src msrc out).events) (hae : a ≠ e) :
    a ∈ G.events := by
  rw [add_events, Finset.mem_insert] at ha
  exact ha.resolve_left hae

/-- An addition whose new event reads no send keeps the `p2p` conditions. -/
theorem P2P.add_nosnd (hG : G.Wf) (hidx : e.idx = G.cnt e.tid) (hP : G.P2P)
    (hsrc : ∀ s, src ≠ some (.snd s)) : (G.add e src msrc out).P2P := by
  have he := hG.not_mem_of_idx_eq_cnt hidx
  have hrf : ∀ r s, (G.add e src msrc out).rf r = some (.snd s) →
      r ≠ e ∧ G.rf r = some (.snd s) := by
    intro r s h
    by_cases hre : r = e
    · subst hre
      rw [add_rf, Function.update_self] at h
      exact (hsrc s h).elim
    · rw [add_rf, Function.update_of_ne hre] at h
      exact ⟨hre, h⟩
  have hne : ∀ x ∈ G.events, x ≠ e := fun x hx h => he (h ▸ hx)
  refine ⟨fun s' hs' s hs r hr ⟨hso, hd, hr', hv⟩ => ?_,
    fun r hr q hq s' hs' s hs ⟨hpo, hq', hso, hd, hr', hv⟩ => ?_⟩
  · obtain ⟨hre, hrG⟩ := hrf r s hr'
    have hsG := hG.rf_mem r s hrG
    have hs'e : s' ≠ e := by
      rintro rfl
      exact hG.not_po_add_fresh hidx s hso.2.2
    have hs'G := mem_of_mem_add ((mem_US _).mp hs').1 hs'e
    exact hP.1 s' (mem_US_of_add he hs' hs'G) s hsG r (mem_of_mem_add hr hre)
      ⟨⟨hso.1, hso.2.1, po_add_of_ne hso.2.2 hs'e (hne s hsG)⟩, hd, hrG, hv⟩
  · obtain ⟨hqe, hqG⟩ := hrf q s' hq'
    obtain ⟨hre, hrG⟩ := hrf r s hr'
    have hsG := hG.rf_mem r s hrG
    have hs'G := hG.rf_mem q s' hqG
    exact hP.2 r (mem_of_mem_add hr hre) q (mem_of_mem_add hq hqe) s' hs'G s hsG
      ⟨po_add_of_ne hpo hre hqe, hqG, ⟨hso.1, hso.2.1, po_add_of_ne hso.2.2 (hne s' hs'G)
        (hne s hsG)⟩, hd, hrG, hv⟩

theorem ConsP2P.wf (h : G.ConsP2P) : G.Wf := h.1.1

/-- The empty graph is consistent. -/
theorem consP2P_empty : (Graph.empty : Graph Q).ConsP2P :=
  ⟨(Model.sc : Model Q).empty, fun s' hs' => by simp [Graph.US, Graph.empty] at hs',
    fun r hr => by simp [Graph.empty] at hr⟩

/-- Prefix-closedness: restriction to a causally closed set. -/
theorem ConsP2P.restrict (h : G.ConsP2P) {E : Finset (Ev Q)} (hE : G.Closed E) :
    (G.restrict E).ConsP2P := by
  have hG := h.wf
  have hpo : ∀ {a b : Ev Q}, (G.restrict E).po a b → G.po a b := fun hab =>
    ⟨(Finset.mem_inter.mp hab.1).1, (Finset.mem_inter.mp hab.2.1).1, hab.2.2⟩
  refine ⟨(Model.sc : Model Q).prefixClosed G E h.1 hE,
    fun s' hs' s hs r hr ⟨hso, hd, hr', hv⟩ => ?_,
    fun r hr q hq s' hs' s hs ⟨hrq, hq', hso, hd, hr', hv⟩ => ?_⟩
  · obtain ⟨hrG, hrE⟩ := restrict_rf_eq_some hr'
    obtain ⟨hs'm, hs'S, hs'u⟩ := (mem_US _).mp hs'
    have hs'G := (Finset.mem_inter.mp hs'm).1
    have hsG := (Finset.mem_inter.mp hs).1
    have hrGm := (Finset.mem_inter.mp hr).1
    have hso' : G.soP2P s' s := ⟨hso.1, hso.2.1, hpo hso.2.2⟩
    by_cases hU : s' ∈ G.US
    · exact h.2.1 s' hU s hsG r hrGm ⟨hso', hd, hrG, hv⟩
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
      · exact h.2.2 r hrGm q hqG s' hs'G s hsG ⟨⟨hrGm, hqG, ht.symm, hlt⟩, hq, hso', hd, hrG, hv⟩
  · obtain ⟨hrG, -⟩ := restrict_rf_eq_some hr'
    obtain ⟨hqG, -⟩ := restrict_rf_eq_some hq'
    exact h.2.2 r (Finset.mem_inter.mp hr).1 q (Finset.mem_inter.mp hq).1 s'
      (Finset.mem_inter.mp hs').1 s (Finset.mem_inter.mp hs).1
      ⟨hpo hrq, hqG, ⟨hso.1, hso.2.1, hpo hso.2.2⟩, hd, hrG, hv⟩

/-- A fresh send extends. -/
theorem ConsP2P.add_send (h : G.ConsP2P) (hidx : e.idx = G.cnt e.tid) (hS : e.IsSend) :
    (G.add e none none none).ConsP2P :=
  ⟨(Model.sc : Model Q).ext_send G e h.1 hidx hS, h.2.add_nosnd h.wf hidx (fun _ h => by simp at h)⟩

/-- A fresh block or error event extends. -/
theorem ConsP2P.add_loc (h : G.ConsP2P) (hidx : e.idx = G.cnt e.tid) (hL : e.IsLoc) :
    (G.add e none none none).ConsP2P :=
  ⟨(Model.sc : Model Q).ext_loc G e h.1 hidx hL, h.2.add_nosnd h.wf hidx (fun _ h => by simp at h)⟩

/-- A fresh ND event extends with every outcome of its set. -/
theorem ConsP2P.add_nd (h : G.ConsP2P) (hidx : e.idx = G.cnt e.tid) (hN : e.IsND) {v : Val}
    (hv : v ∈ e.ndSet) : (G.add e none none (some v)).ConsP2P :=
  ⟨(Model.sc : Model Q).ext_nd G e v h.1 hidx hN hv,
    h.2.add_nosnd h.wf hidx (fun _ h => by simp at h)⟩

/-- A fresh non-blocking receive extends with `⊥`. -/
theorem ConsP2P.add_bot (h : G.ConsP2P) (hidx : e.idx = G.cnt e.tid) (hNB : e.IsRecvNB) :
    (G.add e (some .bot) none none).ConsP2P :=
  ⟨(Model.sc : Model Q).ext_bot G e h.1 hidx hNB,
    h.2.add_nosnd h.wf hidx (fun _ h => by simp at h)⟩

/-- A fresh read extends reading the `co`-last write of its location. -/
theorem ConsP2P.add_read (h : G.ConsP2P) (hidx : e.idx = G.cnt e.tid) {x : Loc}
    (hx : e.IsReadOf x) : (G.add e none (some (G.maxWrite x)) none).ConsP2P :=
  ⟨(Model.sc : Model Q).ext_read G e x h.1 hidx hx,
    h.2.add_nosnd h.wf hidx (fun _ h => by simp at h)⟩

/-- A fresh write extends placed `co`-last. -/
theorem ConsP2P.add_write (h : G.ConsP2P) (hidx : e.idx = G.cnt e.tid) {x : Loc}
    (hx : e.IsWriteOf x) : (G.add e none none none).ConsP2P :=
  ⟨(Model.sc : Model Q).ext_write G e x h.1 hidx hx,
    h.2.add_nosnd h.wf hidx (fun _ h => by simp at h)⟩

/-- A fresh blocking receive has a consistent source (an unread matching send that no unread
matching send of its channel precedes), or every matching send is read. -/
theorem ConsP2P.ext_recvB (h : G.ConsP2P) (hidx : e.idx = G.cnt e.tid) (hB : e.IsRecvB) :
    (∃ s ∈ G.S, (G.add e (some (.snd s)) none none).ConsP2P) ∨
      (∀ s ∈ G.S, s.Matches e → ∃ r ∈ G.events, G.rf r = some (.snd s)) := by
  classical
  by_cases hex : ∃ s ∈ G.US, s.Matches e
  · obtain ⟨s, hsU, hsm, hmin⟩ : ∃ s ∈ G.US, s.Matches e ∧
        ∀ s' ∈ G.US, s'.Matches e → s.idx ≤ s'.idx := by
      have hne : (G.US.filter (fun s => s.Matches e)).Nonempty := by
        obtain ⟨s, hs, hm⟩ := hex
        exact ⟨s, Finset.mem_filter.mpr ⟨hs, hm⟩⟩
      obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image _ Ev.idx hne
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
      exact ⟨s, hs1, hs2, fun s' h1 h2 => hmin s' (Finset.mem_filter.mpr ⟨h1, h2⟩)⟩
    have hG := h.wf
    have he := hG.not_mem_of_idx_eq_cnt hidx
    have hne : ∀ x ∈ G.events, x ≠ e := fun x hx h => he (h ▸ hx)
    have hsG : s ∈ G.events := ((mem_US _).mp hsU).1
    refine Or.inl ⟨s, (mem_S _).mpr ⟨hsG, ((mem_US _).mp hsU).2.1⟩, ?_, ?_, ?_⟩
    · exact Model.ext_aux h.1 hidx (by simp [hB.isRecv]) (by simp)
        (fun s' h' => by cases h'; exact ⟨hsU, hsm⟩) (Or.inl rfl)
        (by simpa using fun h => Ev.IsRead.not_liftM h hB) (by simp [hB.isRecv.not_isND])
        (by simp)
    · intro s₁ hs₁ s₂ hs₂ r hr ⟨hso, hd, hr', hv⟩
      have hs₁e : s₁ ≠ e := fun h' => hso.1.not_isRecv (by rw [h']; exact hB.isRecv)
      have hs₁G := mem_of_mem_add ((mem_US _).mp hs₁).1 hs₁e
      have hs₁U := mem_US_of_add he hs₁ hs₁G
      by_cases hre : r = e
      · subst hre
        rw [add_rf, Function.update_self] at hr'
        cases hr'
        have hso' := po_add_of_ne hso.2.2 hs₁e (hne s hsG)
        have hm := Ev.matches_of_p2p hsm hso.1 hso.2.1 hd hv
        have := hmin s₁ hs₁U hm
        have := hso'.2.2.2
        omega
      · rw [add_rf, Function.update_of_ne hre] at hr'
        have hs₂G := hG.rf_mem r s₂ hr'
        exact h.2.1 s₁ hs₁U s₂ hs₂G r (mem_of_mem_add hr hre)
          ⟨⟨hso.1, hso.2.1, po_add_of_ne hso.2.2 hs₁e (hne s₂ hs₂G)⟩, hd, hr', hv⟩
    · intro r hr q hq s₁ hs₁ s₂ hs₂ ⟨hpo, hq', hso, hd, hr', hv⟩
      have hre : r ≠ e := by
        rintro rfl
        exact hG.not_po_add_fresh hidx q hpo
      rw [add_rf, Function.update_of_ne hre] at hr'
      have hs₂G := hG.rf_mem r s₂ hr'
      have hrG := mem_of_mem_add hr hre
      by_cases hqe : q = e
      · subst hqe
        rw [add_rf, Function.update_self] at hq'
        cases hq'
        exact h.2.1 s hsU s₂ hs₂G r hrG
          ⟨⟨hso.1, hso.2.1, po_add_of_ne hso.2.2 (hne s hsG) (hne s₂ hs₂G)⟩, hd, hr', hv⟩
      · rw [add_rf, Function.update_of_ne hqe] at hq'
        have hs₁G := hG.rf_mem q s₁ hq'
        exact h.2.2 r hrG q (mem_of_mem_add hq hqe) s₁ hs₁G s₂ hs₂G
          ⟨po_add_of_ne hpo hre hqe, hq',
            ⟨hso.1, hso.2.1, po_add_of_ne hso.2.2 (hne s₁ hs₁G) (hne s₂ hs₂G)⟩, hd, hr', hv⟩
  · refine Or.inr fun s hs hm => ?_
    by_contra hn
    push_neg at hn
    exact hex ⟨s, (mem_US _).mpr ⟨((mem_S _).mp hs).1, ((mem_S _).mp hs).2, hn⟩, hm⟩

end Graph

variable [DecidableEq Q] [Membership Val Q]

/-- **SC with point-to-point messages is a model.** -/
def Model.p2p : Model Q where
  cons := Graph.ConsP2P
  wf := fun _ h => h.wf
  empty := Graph.consP2P_empty
  prefixClosed := fun _ _ h hE => h.restrict hE
  ext_send := fun _ _ h hidx hS => h.add_send hidx hS
  ext_loc := fun _ _ h hidx hL => h.add_loc hidx hL
  ext_nd := fun _ _ _ h hidx hN hv => h.add_nd hidx hN hv
  ext_bot := fun _ _ h hidx hNB => h.add_bot hidx hNB
  ext_recvB := fun _ _ h hidx hB => h.ext_recvB hidx hB
  ext_read := fun _ _ _ h hidx hx => h.add_read hidx hx
  ext_write := fun _ _ _ h hidx hx => h.add_write hidx hx

/-- A point-to-point consistent graph is SC consistent. -/
theorem Model.p2p_cons_sc {G : Graph Q} (h : (Model.p2p : Model Q).cons G) :
    (Model.sc : Model Q).cons G := h.1

/-! ### The bridge to Must -/

section Bridge

variable {G : Must.Graph Q}

theorem soP2P_ofMust_iff (a b : Must.Ev Q) :
    (Graph.ofMust G).soP2P (Ev.ofMust a) (Ev.ofMust b) ↔ G.soP2P a b := by
  unfold Graph.soP2P Must.Graph.soP2P Must.Graph.soP2PWith
  rw [Graph.po_ofMust_iff]
  exact Iff.rfl

theorem rf_ofMust_snd_iff (r s : Must.Ev Q) :
    (Graph.ofMust G).rf (Ev.ofMust r) = some (.snd (Ev.ofMust s)) ↔ G.rf r = some (.snd s) := by
  rw [Graph.ofMust_rf, Option.map_eq_some_iff]
  constructor
  · rintro ⟨src, hsrc, he⟩
    cases src with
    | bot => cases he
    | snd s' =>
      simp only [Src.ofMust, Src.snd.injEq] at he
      rw [Ev.ofMust_injective he] at hsrc
      exact hsrc
  · intro h
    exact ⟨.snd s, h, rfl⟩

theorem mem_US_ofMust_iff (s : Must.Ev Q) : Ev.ofMust s ∈ (Graph.ofMust G).US ↔ s ∈ G.US := by
  rw [Graph.mem_US, Must.Graph.mem_US, Graph.mem_ofMust_events]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h r hr => ?_, fun h x hx => ?_⟩
  · exact fun h' => h (Ev.ofMust r) ((Graph.mem_ofMust_events r).mpr hr)
      ((rf_ofMust_snd_iff r s).mpr h')
  · obtain ⟨r, hr, rfl⟩ := Graph.exists_of_mem_ofMust hx
    exact fun h' => h r hr ((rf_ofMust_snd_iff r s).mp h')

theorem condB_ofMust_iff :
    (Graph.ofMust G).CondB (Graph.ofMust G).soP2P ↔ G.CondB G.soP2P := by
  constructor
  · intro h s' hs' s hs r hr ⟨h1, h2, h3, h4⟩
    exact h (Ev.ofMust s') ((mem_US_ofMust_iff s').mpr hs') (Ev.ofMust s)
      ((Graph.mem_ofMust_events s).mpr hs) (Ev.ofMust r) ((Graph.mem_ofMust_events r).mpr hr)
      ⟨(soP2P_ofMust_iff s' s).mpr h1, h2, (rf_ofMust_snd_iff r s).mpr h3, h4⟩
  · intro h x' hx' x hx y hy ⟨h1, h2, h3, h4⟩
    obtain ⟨s', -, rfl⟩ := Graph.exists_of_mem_ofMust ((Graph.mem_US _).mp hx').1
    obtain ⟨s, hsG, rfl⟩ := Graph.exists_of_mem_ofMust hx
    obtain ⟨r, hrG, rfl⟩ := Graph.exists_of_mem_ofMust hy
    exact h s' ((mem_US_ofMust_iff s').mp hx') s hsG r hrG
      ⟨(soP2P_ofMust_iff s' s).mp h1, h2, (rf_ofMust_snd_iff r s).mp h3, h4⟩

theorem condC_ofMust_iff :
    (Graph.ofMust G).CondC (Graph.ofMust G).soP2P ↔ G.CondC G.soP2P := by
  constructor
  · intro h r hr q hq s' hs' s hs ⟨h0, h1, h2, h3, h4, h5⟩
    exact h (Ev.ofMust r) ((Graph.mem_ofMust_events r).mpr hr) (Ev.ofMust q)
      ((Graph.mem_ofMust_events q).mpr hq) (Ev.ofMust s') ((Graph.mem_ofMust_events s').mpr hs')
      (Ev.ofMust s) ((Graph.mem_ofMust_events s).mpr hs)
      ⟨(Graph.po_ofMust_iff r q).mpr h0, (rf_ofMust_snd_iff q s').mpr h1,
        (soP2P_ofMust_iff s' s).mpr h2, h3, (rf_ofMust_snd_iff r s).mpr h4, h5⟩
  · intro h y hy z hz x' hx' x hx ⟨h0, h1, h2, h3, h4, h5⟩
    obtain ⟨r, hrG, rfl⟩ := Graph.exists_of_mem_ofMust hy
    obtain ⟨q, hqG, rfl⟩ := Graph.exists_of_mem_ofMust hz
    obtain ⟨s', hs'G, rfl⟩ := Graph.exists_of_mem_ofMust hx'
    obtain ⟨s, hsG, rfl⟩ := Graph.exists_of_mem_ofMust hx
    exact h r hrG q hqG s' hs'G s hsG
      ⟨(Graph.po_ofMust_iff r q).mp h0, (rf_ofMust_snd_iff q s').mp h1,
        (soP2P_ofMust_iff s' s).mp h2, h3, (rf_ofMust_snd_iff r s).mp h4, h5⟩

/-- **The bridge to Must**: on an embedded Must graph, `ConsP2P` is Must's `p2p` consistency. -/
theorem consP2P_ofMust_iff :
    (Graph.ofMust G).ConsP2P ↔ (Must.Model.p2p (Q := Q)).cons G := by
  show _ ↔ G.ConsOf (· = .p2p)
  unfold Must.Graph.ConsOf Graph.ConsP2P Graph.P2P Must.Graph.BC
  rw [consSC_ofMust_iff, condB_ofMust_iff, condC_ofMust_iff]
  simp

end Bridge

/-! ### Conservativity -/

/-- Without point-to-point sends, `ConsP2P` is `ConsSC`. -/
theorem consP2P_iff_sc {G : Graph Q} (h : ∀ a ∈ G.events, ¬ a.SendOf .p2p) :
    G.ConsP2P ↔ Model.ConsSC G :=
  ⟨fun h' => h'.1, fun h' => ⟨h', fun s' hs' _ _ _ _ hx => h s' ((Graph.mem_US _).mp hs').1 hx.1.1,
    fun _ _ _ _ s' hs' _ _ hx => h s' hs' hx.2.2.1.1⟩⟩

/-- The program emits no point-to-point send. -/
def Program.NoP2P (P : Program Q) : Prop :=
  ∀ t u d v, P.step t u ≠ some (.msg (.send .p2p d v))

theorem Program.NoP2P.not_nextEv {P : Program Q} (hP : P.NoP2P) {G : Graph Q} {t : Tid}
    {e : Ev Q} (h : P.nextEv G t = some e) : ¬ e.SendOf .p2p := by
  intro hs
  unfold Program.nextEv at h
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨d, v, hd⟩ := hs.p2p_lab
  exact hP _ _ d v (hl.trans (congrArg some hd))

theorem Program.NoP2P.not_exec {P : Program Q} (hP : P.NoP2P) {G : Graph Q} (hE : P.Exec G) :
    ∀ a ∈ G.events, ¬ a.SendOf .p2p := by
  intro a ha hs
  obtain ⟨d, v, hd⟩ := hs.p2p_lab
  exact hP _ _ d v ((hE a ha).trans (congrArg some hd))

theorem usable_p2p_iff_sc {G : Graph Q} (hG : ∀ a ∈ G.events, ¬ a.SendOf .p2p) (e : Ev Q) :
    (Model.p2p : Model Q).Usable G e ↔ (Model.sc : Model Q).Usable G e := by
  unfold Model.Usable
  by_cases hB : e.IsRecvB
  · have he : ¬ e.SendOf .p2p := fun h => h.not_isRecv hB.isRecv
    refine or_congr Iff.rfl (exists_congr fun s => and_congr_right fun _ => ?_)
    refine consP2P_iff_sc fun a ha => ?_
    rw [Graph.add_events, Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact he
    · exact hG a ha
  · exact ⟨fun _ => Or.inl hB, fun _ => Or.inl hB⟩

theorem nextP_p2p_eq_sc (P : Program Q) {G : Graph Q} (hG : ∀ a ∈ G.events, ¬ a.SendOf .p2p) :
    Model.p2p.nextP P G = Model.sc.nextP P G := by
  unfold Model.nextP Model.availM
  congr 1
  apply List.filterMap_congr
  intro t _
  congr 1
  funext e
  rw [Bool.eq_iff_iff, @decide_eq_true_iff _ (Classical.propDecidable _),
    @decide_eq_true_iff _ (Classical.propDecidable _)]
  exact usable_p2p_iff_sc hG e

theorem tieOf_p2p_eq_sc (T : Sel Q) {X : Graph Q} {e : Ev Q}
    (hX : ∀ a ∈ X.events, ¬ a.SendOf .p2p) (he : ¬ e.SendOf .p2p) :
    tieOf Model.p2p T X e = tieOf Model.sc T X e := by
  unfold tieOf Sel.pick Graph.cands
  congr 3
  apply Finset.filter_congr
  intro s _
  rw [consC_iff, consC_iff]
  refine consP2P_iff_sc fun a ha => ?_
  rw [Graph.add_events, Finset.mem_insert] at ha
  rcases ha with rfl | ha
  · exact he
  · exact hX a ha

/-! ### A congruence of the search -/

section Congr

variable {M₁ M₂ : ModelX Q} {tie₁ tie₂ : Tie Q} {n₁ n₂ : Graph Q → Option (Ev Q)}

theorem revCond_congr {H : Config Q} {d e : Ev Q}
    (h : tie₁ (H.ctx d e) d = tie₂ (H.ctx d e) d) : RevCond tie₁ H d e ↔ RevCond tie₂ H d e := by
  unfold RevCond
  rw [h]

theorem mem_ctx {H : Config Q} {d e a : Ev Q} (ha : a ∈ (H.ctx d e).events) : a ∈ H.G.events := by
  simp only [Config.ctx, Graph.remove, Graph.restrict_events, Finset.mem_inter] at ha
  exact ha.1.1

theorem RevGuard.congr {H : Config Q} {r e : Ev Q} (hg : RevGuard tie₁ H r e)
    (ht : ∀ d ∈ H.G.events, tie₁ (H.ctx d e) d = tie₂ (H.ctx d e) d) (he : e ∈ H.G.events) :
    RevGuard tie₂ H r e where
  mem := hg.mem
  target := hg.target
  nporf := hg.nporf
  cond d hd := by
    refine (revCond_congr (ht d ?_)).mp (hg.cond d hd)
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hg.mem
    · simp only [Config.del, Finset.mem_filter] at hd
      exact hd.1
  cond_s := (revCond_congr (ht e he)).mp hg.cond_s

/-- Models, ties and schedulers that agree on the graphs built from events satisfying `A`, where
`A` holds for the events of `c` and its next event, have the same steps from `c`. -/
theorem stepN_congr (A : Ev Q → Prop) {c d : Config Q} (hn : n₁ c.G = n₂ c.G)
    (hcons : ∀ H : Graph Q, (∀ a ∈ H.events, A a) → (M₁.cons H ↔ M₂.cons H))
    (htie : ∀ (X : Graph Q) (x : Ev Q), (∀ a ∈ X.events, A a) → A x → tie₁ X x = tie₂ X x)
    (hA : ∀ a ∈ c.G.events, A a) (hAe : ∀ e, n₁ c.G = some e → A e)
    (h : StepN M₁ tie₁ n₁ c d) : StepN M₂ tie₂ n₂ c d := by
  have hins : ∀ e, A e → ∀ a ∈ insert e c.G.events, A a := fun e he a ha => by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact he
    · exact hA a ha
  have hct : ∀ (H : Config Q) (e : Ev Q), (∀ a ∈ H.G.events, A a) →
      ∀ x ∈ H.G.events, tie₁ (H.ctx x e) x = tie₂ (H.ctx x e) x := fun H e hH x hx =>
    htie _ _ (fun a ha => hH a (mem_ctx ha)) (hH x hx)
  cases h with
  | @nr e src msrc out hN =>
    obtain ⟨hne, hrest⟩ := hN
    have hc := hcons (c.G.add e src msrc out) (hins _ (hAe _ hne))
    rw [hc] at hrest
    exact .nr ⟨hn.symm.trans hne, hrest⟩
  | nrW hne hx hpos hc =>
    exact .nrW (hn.symm.trans hne) hx hpos
      ((hcons (c.G.addAt _ _) (hins _ (hAe _ hne))).mp hc)
  | revS hne hS hg hc =>
    have hH := hins _ (hAe _ hne)
    refine .revS (hn.symm.trans hne) hS
      (hg.congr (hct _ _ hH) (Finset.mem_insert_self _ _)) ((hcons _ fun a ha => hH a ?_).mp hc)
    simp only [Config.revisitCfgS, Graph.setRF, Graph.remove, Graph.restrict_events,
      Finset.mem_inter] at ha
    exact ha.1
  | revW hne hx hg hpos hc =>
    have hH := hins _ (hAe _ hne)
    refine .revW (hn.symm.trans hne) hx
      (hg.congr (hct _ _ hH) (Finset.mem_insert_self _ _)) hpos ((hcons _ fun a ha => ?_).mp hc)
    simp only [Config.revisitCfgW, Graph.setMRF, Graph.addAt, Graph.remove,
      Graph.restrict_events, Finset.mem_insert, Finset.mem_inter] at ha
    rcases ha with rfl | ha
    · exact hAe _ hne
    · exact hH a ha.1

end Congr

theorem stepX_p2p_sc {T : Sel Q} {P : Program Q} (hP : P.NoP2P) {c d : Config Q}
    (hE : P.Exec c.G) :
    (StepX Model.p2p (tieOf Model.p2p T) P c d → StepX Model.sc (tieOf Model.sc T) P c d) ∧
      (StepX Model.sc (tieOf Model.sc T) P c d → StepX Model.p2p (tieOf Model.p2p T) P c d) := by
  have hA := hP.not_exec hE
  have hn := nextP_p2p_eq_sc P hA
  constructor
  · exact stepN_congr (fun a => ¬ a.SendOf .p2p) hn
      (fun H hH => consP2P_iff_sc hH) (fun X x hX hx => tieOf_p2p_eq_sc T hX hx) hA
      (fun e he => by
        obtain ⟨t, ht⟩ := Model.exists_nextEv_of_nextP he
        exact hP.not_nextEv ht)
  · exact stepN_congr (fun a => ¬ a.SendOf .p2p) hn.symm
      (fun H hH => (consP2P_iff_sc hH).symm) (fun X x hX hx => (tieOf_p2p_eq_sc T hX hx).symm)
      hA
      (fun e he => by
        obtain ⟨t, ht⟩ := Model.exists_nextEv_of_nextP he
        exact hP.not_nextEv ht)

/-- **Conservativity**: for a program without point-to-point sends, the search with
point-to-point messages reaches exactly the configurations of the search under SC, for every
selection. -/
theorem reachX_p2p_iff_sc (T : Sel Q) {P : Program Q} (hP : P.NoP2P) {c : Config Q} :
    ReachX Model.p2p (tieOf Model.p2p T) P c ↔ ReachX Model.sc (tieOf Model.sc T) P c := by
  constructor
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail hr hs ih => exact ih.tail ((stepX_p2p_sc hP (ReachX.sound hr).exec).1 hs)
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail hr hs ih => exact ih.tail ((stepX_p2p_sc hP (ReachX.sound hr).exec).2 hs)

end Mixed.Pf

#print axioms Mixed.Pf.Model.p2p
#print axioms Mixed.Pf.consP2P_ofMust_iff
#print axioms Mixed.Pf.consP2P_iff_sc
#print axioms Mixed.Pf.reachX_p2p_iff_sc
