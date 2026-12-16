import Mazurkiewicz.Mixed.Proof.ExclBasic
import Mazurkiewicz.Mixed.Proof.Loop

/-!
# Mixed with exclusive accesses: the structural model, availability, soundness

* `Model.wfM`: the structural model, whose consistency is well-formedness. `Config.Inv` for it is
  `Config.InvS` (`Config.invS_iff`), so the invariant lemmas of `Step.lean` and `Inv.lean` apply
  to graphs that need not be consistent, such as the guard graph `c + e` of a revisit step.
* `availM_stableX`: `availM_stable` for `ModelX`.
* `guard_invS`, `InvS.revisitS_invE`, `InvS.revisitW_invE`: the guard graph is structurally sound,
  and a consistent revisit successor of a structurally sound guard graph satisfies `InvE`.
* `ReachE.sound`, `reported_mem_semE`: soundness of the search with exclusive accesses.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation Graph

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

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

/-! ### Availability -/

section Avail

variable {M : ModelX Q} {R : Program Q}

/-- `availM_stable` for `ModelX`: an event usable in `G ⊑ G'` and not in `G'` is usable in `G'`.
`availM_stable` is stated for `Model`; the proof is the same, with `us_of_cons_add` taken for the
structural model. -/
theorem availM_stableX {G G' : Graph Q} (hG : M.cons G) (hE : R.Exec G) (hG' : M.cons G')
    (hE' : R.Exec G') (hp : G.IsPrefixOf G') {e : Ev Q} (he : e ∈ M.availM R G)
    (heG' : e ∉ G'.events) : e ∈ M.availM R G' := by
  have hGw := M.wf _ hG
  have hG'w := M.wf _ hG'
  have hsub := hp.events_subset
  obtain ⟨t, ht, hn, hu⟩ := ModelX.mem_availM_iff'.mp he
  have het : e.tid = t := nextEv_tid hn
  have hthr := fun {x : Ev Q} (hx : x ∈ G'.events) (hxt : x.tid = t) =>
    thread_eq_of_not_mem hGw hG'w hE' hp hn heG' hx hxt
  have hn' : R.nextEv G' t = some e := by
    rw [nextEv_congr_thread (G := G) (G' := G') (fun x hxt => ⟨fun h => hsub h, fun h => hthr h hxt⟩)
      (fun x hx _ => ⟨hp.rf_eq hx, hp.mrf_eq hx, hp.nd_eq hx⟩)]
    exact hn
  refine ModelX.mem_availM_iff'.mpr ⟨t, ht, hn', ?_⟩
  rcases hu with hu | ⟨s, -, hc⟩
  · exact Or.inl hu
  · by_cases hB : e.IsRecvB
    · right
      have heG : e ∉ G.events := fun h => heG' (hsub h)
      obtain ⟨hs, hm⟩ := us_of_cons_add (M := Model.wfM) hGw heG (M.wf _ hc)
      obtain ⟨hs1, hs2, hs3⟩ := G.mem_US.mp hs
      have hidx' : e.idx = G'.cnt e.tid := het ▸ R.idx_of_nextEv hn'
      rcases M.ext_recvB G' e hG' hidx' hB with h | h
      · exact h
      · exfalso
        obtain ⟨q, hq, hrf⟩ := h s ((Graph.mem_S _).mpr ⟨hsub hs1, hs2⟩) hm
        have hmq := hG'w.rf_match _ _ hrf
        have hqt : q.tid = t := (hmq.tid_eq hm).trans het
        have hqG := hthr hq hqt
        exact hs3 q hqG (by rw [hp.rf_eq hqG]; exact hrf)
    · exact Or.inl hB

end Avail

/-! ### The guard graph -/

section Guard

variable {M : ModelX Q} {R : Program Q}

/-- **The guard graph is structurally sound**: for the next event `e` of a thread of a
configuration with `InvE`, `c + e` satisfies `InvS`, and `c.G` is a prefix of it. Proved with
`Inv.add` for the structural model. -/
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

/-- `Inv.revisitS` from the structural invariant of the guard graph: a consistent send revisit
successor satisfies `InvE`. -/
theorem Config.InvS.revisitS_invE {H : Config Q} (hH : H.InvS R) {r e : Ev Q} (he : e ∈ H.G.events)
    (hlast : ∀ x ∈ H.G.events, x ≠ e → H.pos x < H.pos e) (hnp : ¬ H.G.porf r e)
    (hcons : M.cons (H.revisitCfgS r e).G) : (H.revisitCfgS r e).InvE M R :=
  (invS_iff.mpr ((invS_iff.mp hH).revisitS he hlast hnp (M.wf _ hcons))).invE hcons

/-- `Inv.revisitW` from the structural invariant of the guard graph. -/
theorem Config.InvS.revisitW_invE {H : Config Q} (hH : H.InvS R) {r e : Ev Q} (he : e ∈ H.G.events)
    (hlast : ∀ x ∈ H.G.events, x ≠ e → H.pos x < H.pos e) (hnp : ¬ H.G.porf r e) {wp : MSrc Q}
    (hcons : M.cons (H.revisitCfgW r e wp).G) : (H.revisitCfgW r e wp).InvE M R :=
  (invS_iff.mpr ((invS_iff.mp hH).revisitW he hlast hnp (M.wf _ hcons))).invE hcons

end Guard

/-! ### Soundness -/

section Sound

variable {M : ModelX Q} {P : XProg Q} {tie : Tie Q}

theorem Config.InvE.init : (Config.init : Config Q).InvE M P.toProgram :=
  (invS_iff.mpr (inv_init (M := Model.wfM))).invE M.empty

/-- The invariant is preserved by every step (`StepX.inv`). -/
theorem StepE.invE {c c' : Config Q} (h : StepE M tie P c c') (hc : c.InvE M P.toProgram) :
    c'.InvE M P.toProgram := by
  cases h with
  | @nr e src msrc out h =>
    obtain ⟨hn, -⟩ := schedSel_nextE.nextEv_of_next h.1
    have hidx := P.idx_of_nextEv hn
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
    obtain ⟨hn, -⟩ := schedSel_nextE.nextEv_of_next hn
    exact (invS_iff.mpr (hc.inv.addAt hn (M.wf _ hcons))).invE hcons
  | revS hn hS hg hcons =>
    obtain ⟨hn, -⟩ := schedSel_nextE.nextEv_of_next hn
    obtain ⟨hH, -⟩ := guard_invS hc hn (Or.inl hS)
    obtain ⟨h1, -, h3⟩ := add_facts hc.inv hn
    exact hH.revisitS_invE h1 h3 hg.nporf hcons
  | revW hn hx hg _ hcons =>
    obtain ⟨hn, -⟩ := schedSel_nextE.nextEv_of_next hn
    obtain ⟨hH, -⟩ := guard_invS hc hn (Or.inr hx.isWrite)
    obtain ⟨h1, -, h3⟩ := add_facts hc.inv hn
    exact hH.revisitW_invE h1 h3 hg.nporf hcons

/-- **Soundness** (`ReachX.sound`): every reached configuration satisfies the invariant; its graph
is a well-formed, consistent execution. -/
theorem ReachE.sound {c : Config Q} (h : ReachE M tie P c) : c.InvE M P.toProgram := by
  induction h with
  | refl => exact Config.InvE.init
  | tail _ hs ih => exact hs.invE ih

/-- A reached configuration without a next event has a graph in the semantics
(`reported_mem_semX`). -/
theorem reported_mem_semE {c : Config Q} (h : ReachE M tie P c) (hn : M.nextE P c.G = none) :
    M.SemE P.toProgram c.G := by
  have hI := h.sound
  exact ⟨hI.wf, hI.exec, hI.cons, nextE_eq_none_iff.mp hn⟩

end Sound

end Mixed.Pf
