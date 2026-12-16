import Mazurkiewicz.Mixed.Proof.Paths
import Mazurkiewicz.Mixed.Proof.Total
import Mazurkiewicz.Must.OptimalUnique

/-!
# Mixed: the forcing argument (A.19) and optimality (Must's `OptimalUnique.lean`, part 2)

Mirrors `Must/OptimalUnique.lean` lines 500–1342. Differences:
* Case 1 is a non-revisit step `StepNR` (`nr` or `nrW`); the successor is identified with the
  result of `GetNext` through `Sub` (sources, outcomes, and the restricted `co`), where the `co`
  of the events present along the path is carried by `StepSeqN.co_persist` (the
  `co`-last guard graph is never compared with `G_t`).
* Case 2 has a receive form (`case2S`) and a read form (`case2W`); in the read form the position
  `wp` of the write is forced by `PosAgree.unique`.
* `TauFacts.replay` is `revCond_iff_replay` with the replay base `G_p` (with `co`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : ModelX Q} {P : Program Q} {tie : Tie Q} {next : Graph Q → Option (Ev Q)}
  {pend : Graph Q → Ev Q → Prop} {J : Config Q → Prop}

/-! ### Generic facts -/

theorem Config.eq_of_G_order {a b : Config Q} (hG : a.G = b.G) (ho : a.order = b.order) :
    a = b := by
  cases a
  cases b
  simp only at hG ho
  rw [hG, ho]

/-- On events of `X`, the restricted `co` of `G` is that of `X`. -/
theorem Sub.co_filter {X G : Graph Q} (h : Sub X G) {E : Finset (Ev Q)} (hE : E ⊆ X.events)
    (l : Loc) :
    (G.co l).filter (fun z => decide (z ∈ E)) = (X.co l).filter (fun z => decide (z ∈ E)) := by
  rw [← h.2 l, List.filter_filter]
  refine List.filter_congr fun z _ => ?_
  by_cases hz : z ∈ E
  · simp [hz, hE hz]
  · simp [hz]

/-- A graph contained in `G` is `G` restricted to its events. -/
theorem Sub.eq_restrict {X G : Graph Q} (h : Sub X G) (hX : X.Supp) :
    X = G.restrict X.events := by
  apply Graph.ext
  · ext x
    simp only [restrict_events, Finset.mem_inter]
    exact ⟨fun hx => ⟨(h.1 x hx).1, hx⟩, fun hx => hx.2⟩
  · funext x
    rw [restrict_rf]
    split_ifs with hx
    · exact (h.1 x hx).2.1.symm
    · exact (hX.1 x hx).1
  · funext x
    rw [restrict_mrf]
    split_ifs with hx
    · exact (h.1 x hx).2.2.1.symm
    · exact (hX.1 x hx).2.1
  · funext x
    rw [restrict_nd]
    split_ifs with hx
    · exact (h.1 x hx).2.2.2.symm
    · exact (hX.1 x hx).2.2
  · funext l
    rw [restrict_co]
    exact (h.2 l).symm

/-- `co` persistence along a segment of a path. -/
theorem StepSeqN.co_persist (hS : SchedSel M P pend next) {c d : Config Q} {πs : List (Config Q)} (h : StepSeqN M tie next c πs d)
    (hc : c.InvE M P) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ πs.length) {E : Finset (Ev Q)}
    (hE : ∀ m, i ≤ m → m ≤ k → E ⊆ (pt c πs m).G.events) (l : Loc) :
    ((pt c πs k).G.co l).filter (fun z => decide (z ∈ E)) =
      ((pt c πs i).G.co l).filter (fun z => decide (z ∈ E)) := by
  obtain ⟨S, hS', hm⟩ := h.segment_mem hik hk
  refine hS'.co_filter hS (h.pt_inv hS hc (by omega)) (hE i le_rfl hik) (fun d' hd' => ?_) l
  obtain ⟨m, h1, h2, rfl⟩ := hm d' hd'
  exact hE m (by omega) h2

/-- The events of a configuration are in every configuration that freezes it. -/
theorem Frozen.mem {c d : Config Q} (hc : c.InvE M P) (hd : d.InvE M P)
    (hf : Frozen c.order.length c d) {x : Ev Q} (hx : x ∈ c.G.events) : x ∈ d.G.events :=
  (hd.mem x).mp (hf.1.subset (by rw [List.take_length]; exact (hc.mem x).mpr hx))

theorem Frozen.src {c d : Config Q} (hc : c.InvE M P) (hf : Frozen c.order.length c d) {x : Ev Q}
    (hx : x ∈ c.G.events) : d.G.rf x = c.G.rf x ∧ d.G.mrf x = c.G.mrf x ∧ d.G.nd x = c.G.nd x :=
  hf.2 x (by rw [List.take_length]; exact (hc.mem x).mpr hx)

/-- A path whose configuration at `j` has the sources of `c` freezes `c` up to `j`. -/
theorem frozen_upto (hS : SchedSel M P pend next) (hT : TieQ9E M tie)
    {c d : Config Q} {πs : List (Config Q)}
    (hc : c.InvE M P) (h : StepSeqN M tie next c πs d) {j : ℕ} (hj : j ≤ πs.length)
    (hfin : ∀ x ∈ c.G.events, (pt c πs j).G.rf x = c.G.rf x ∧ (pt c πs j).G.mrf x = c.G.mrf x) :
    ∀ i ≤ j, Frozen c.order.length c (pt c πs i) := by
  have hA18 := no_revisit_of_prefix'N hS hT hc (h.segment_take hj) hfin
  intro i hi
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · exact frozen_refl _ c
  · obtain ⟨h1, h2⟩ := hA18 _ (StepSeqN.pt_mem_take hi0 hi hj)
    refine ⟨by rwa [List.take_length], fun y hy => ?_⟩
    rw [List.take_length] at hy
    exact h2 y ((hc.mem y).mp hy)

/-- Must's `next_after_frozen`: the first step is a non-revisit step adding `next(c.G)`, which
stays right after `c` (`AfterJ`, with the sources and outcome it got at step 1). -/
theorem next_after_frozen (hS : SchedSel M P pend next) (hT : TieQ9E M tie)
    {c d : Config Q} {πs : List (Config Q)}
    (hc : c.InvE M P) (h : StepSeqN M tie next c πs d) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ πs.length)
    (hfin : ∀ x ∈ c.G.events, (pt c πs j).G.rf x = c.G.rf x ∧ (pt c πs j).G.mrf x = c.G.mrf x)
    {e : Ev Q} (hn : next c.G = some e) :
    StepNRN M next c (pt c πs 1) ∧ (pt c πs 1).G.events = insert e c.G.events ∧
      (pt c πs 1).order = c.order ++ [e] ∧
      ∀ i, 1 ≤ i → i ≤ j → AfterJ c e ((pt c πs 1).G.rf e) ((pt c πs 1).G.mrf e)
        ((pt c πs 1).G.nd e) (pt c πs i) := by
  have hfrz := frozen_upto hS hT hc h hj hfin
  have hnr : StepNRN M next c (pt c πs 1) := first_step_nr hS hc (h.step' (i := 0) (by omega))
    (fun y hy => ⟨((hfrz 1 hj1).src hc hy).1, ((hfrz 1 hj1).src hc hy).2.1⟩)
  obtain ⟨e', hn', hev, hord⟩ := hnr.facts
  have he : e' = e := Option.some.inj (hn'.symm.trans hn)
  subst he
  refine ⟨hnr, hev, hord, fun i hi1 hij => ?_⟩
  induction i, hi1 using Nat.le_induction with
  | base => exact ⟨by rw [hord], rfl, Or.inl ⟨rfl, rfl⟩⟩
  | succ i hi ih =>
    exact after_frozen_step hS hc (h.step' (by omega)) (h.pt_inv hS hc (by omega))
      (hfrz i (by omega)) (hfrz (i + 1) hij) (ih (by omega))

/-- The order-prefix part of `next_after_frozen` (Must's `prefix_next_of_frozen`). -/
theorem prefix_next_of_frozen (hS : SchedSel M P pend next) (hT : TieQ9E M tie)
    {c d : Config Q} {πs : List (Config Q)}
    (hc : c.InvE M P) (h : StepSeqN M tie next c πs d) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ πs.length)
    (hfin : ∀ x ∈ c.G.events, (pt c πs j).G.rf x = c.G.rf x ∧ (pt c πs j).G.mrf x = c.G.mrf x)
    {e : Ev Q} (hn : next c.G = some e) : c.order ++ [e] <+: (pt c πs j).order :=
  ((next_after_frozen hS hT hc h hj1 hj hfin hn).2.2.2 j hj1 le_rfl).1

/-! ### Case 1 -/

/-- Case 1 of the forcing argument: a path from `c` that reaches a configuration containing `Gt`
starts with the non-revisit step of `GetNext` (with its write position). -/
theorem forced_case1 (hS : SchedSel M P pend next) (hT : TieQ9E M tie)
    {c c' d : Config Q} {Gt : Graph Q} {e₁ : Ev Q}
    {πs : List (Config Q)} (hd : CallDomN M P next J c Gt e₁) (hs : StepNRN M next c c')
    (hpf : Pfx M P c'.G Gt) (hπ : StepSeqN M tie next c πs d) {j : ℕ} (hj : j ≤ πs.length)
    (hsub : Sub Gt (pt c πs j).G) : [c'] <+: πs ∧ 1 ≤ j := by
  have hc := hd.inv
  obtain ⟨e, hn, hev', hord'⟩ := hs.facts
  have hcGt := hd.pfx.events_subset
  have heC' : e ∈ c'.G.events := by rw [hev']; exact Finset.mem_insert_self _ _
  have heGt : e ∈ Gt.events := hpf.events_subset heC'
  have heA : e ∉ c.G.events :=
    hc.wf.not_mem_of_idx_eq_cnt (P.idx_of_nextEv ((hS.nextEv_of_next hn).1))
  have hfin : ∀ x ∈ c.G.events, (pt c πs j).G.rf x = c.G.rf x ∧
      (pt c πs j).G.mrf x = c.G.mrf x := fun x hx' =>
    ⟨(hsub.1 x (hcGt hx')).2.1.trans (hd.pfx.rf_eq hx').symm,
      (hsub.1 x (hcGt hx')).2.2.1.trans (hd.pfx.mrf_eq hx').symm⟩
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | h'
    · exact absurd (hsub.1 e heGt).1 heA
    · exact h'
  obtain ⟨-, hev, hord, hJ⟩ := next_after_frozen hS hT hc hπ hj1 hj hfin hn
  have hfrz := frozen_upto hS hT hc hπ hj hfin
  have h1i := hπ.pt_inv hS hc (i := 1) (by omega)
  have hjw := (hπ.pt_inv hS hc hj).wf
  have hevs : (pt c πs 1).G.events = c'.G.events := hev.trans hev'.symm
  -- `c'` is contained in step 1
  have hE : ∀ m, 1 ≤ m → m ≤ j → c'.G.events ⊆ (pt c πs m).G.events := by
    intro m h1 h2 x hx
    rw [hev', Finset.mem_insert] at hx
    have hmi := hπ.pt_inv hS hc (i := m) (by omega)
    rcases hx with rfl | hx
    · exact (hmi.mem x).mp ((hJ m h1 h2).1.subset (by simp))
    · exact (hfrz m h2).mem hc hmi hx
  have hval : ∀ x ∈ c'.G.events, (pt c πs 1).G.rf x = c'.G.rf x ∧
      (pt c πs 1).G.mrf x = c'.G.mrf x ∧ (pt c πs 1).G.nd x = c'.G.nd x := by
    intro x hx
    rw [hev', Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · have J := hJ j hj1 le_rfl
      have hGt := hsub.1 x heGt
      have hrf : Gt.rf x = c'.G.rf x := (hpf.rf_eq heC').symm
      have hmrf : Gt.mrf x = c'.G.mrf x := (hpf.mrf_eq heC').symm
      have hnd : Gt.nd x = c'.G.nd x := (hpf.nd_eq heC').symm
      refine ⟨?_, ?_, J.2.1.symm.trans (hGt.2.2.2.trans hnd)⟩ <;>
      rcases J.2.2 with ⟨h1, h2⟩ | ⟨t, ht, htc⟩
      · exact h1.symm.trans (hGt.2.1.trans hrf)
      · exfalso
        rw [hGt.2.1, hrf, hGt.2.2.1, hmrf] at ht
        obtain ⟨htm, -, -, -, hne⟩ := hpf.wf.reads_kind ht
        rw [hev', Finset.mem_insert] at htm
        exact htc (htm.resolve_left hne)
      · exact h2.symm.trans (hGt.2.2.1.trans hmrf)
      · exfalso
        rw [hGt.2.1, hrf, hGt.2.2.1, hmrf] at ht
        obtain ⟨htm, -, -, -, hne⟩ := hpf.wf.reads_kind ht
        rw [hev', Finset.mem_insert] at htm
        exact htc (htm.resolve_left hne)
    · obtain ⟨h1, h2, h3⟩ := (hfrz 1 hj1).src hc hx
      have hxC' : x ∈ c'.G.events := by rw [hev']; exact Finset.mem_insert_of_mem hx
      exact ⟨h1.trans ((hd.pfx.rf_eq hx).trans (hpf.rf_eq hxC').symm),
        h2.trans ((hd.pfx.mrf_eq hx).trans (hpf.mrf_eq hxC').symm),
        h3.trans ((hd.pfx.nd_eq hx).trans (hpf.nd_eq hxC').symm)⟩
  have hsub1 : Sub c'.G (pt c πs 1).G := by
    refine ⟨fun x hx => ⟨hevs ▸ hx, hval x hx⟩, fun l => ?_⟩
    rw [← hπ.co_persist hS hc hj1 hj hE l, hsub.co_filter hpf.events_subset l, ← hpf.co_eq l]
  have hG : c'.G = (pt c πs 1).G := by
    rw [hsub1.eq_restrict hpf.wf.supp, ← hevs, h1i.wf.restrict_self]
  have hp1 : pt c πs 1 = c' := Config.eq_of_G_order hG.symm (hord.trans hord'.symm)
  rcases πs with _ | ⟨y, ys⟩
  · simp at hj
    omega
  · have hy : y = c' := hp1
    subst hy
    exact ⟨⟨ys, rfl⟩, hj1⟩

/-! ### Case 2: the revisit of `r₀` by `p₀` -/

/-- Must's `TauFacts`, mixed: the facts at the revisit of `r₀` by `p₀` from `h`. -/
structure TauFacts (M : ModelX Q) (tie : Tie Q) (P : Program Q) (next : Graph Q → Option (Ev Q))
    (c : Config Q) (Gt : Graph Q)
    (r₀ p₀ : Ev Q) (h cτ : Config Q) : Prop where
  next : next h.G = some p₀
  guard : RevGuard tie (h.add p₀ none none none) r₀ p₀
  base : (h.add p₀ none none none).base r₀ p₀ = (prefixExt c.G Gt p₀).events
  replay : Replay tie P (prefixExt c.G Gt p₀) (r₀ :: (h.add p₀ none none none).delList r₀ p₀) h.G
  frozen : ∀ x ∈ c.G.events, h.G.rf x = c.G.rf x ∧ h.G.mrf x = c.G.mrf x
  inv : h.InvE M P
  hinv : (h.add p₀ none none none).Inv Model.wfM P
  stepS : r₀.IsRecv → cτ = (h.add p₀ none none none).revisitCfgS r₀ p₀
  stepW : r₀.IsRead → ∃ x wp, p₀.IsWriteOf x ∧
    cτ = (h.add p₀ none none none).revisitCfgW r₀ p₀ wp ∧
    PosAgree ((keptG (h.add p₀ none none none) r₀ p₀).co x) p₀ wp
      ((Gt.co x).filter (fun z => decide (z ∈ insert p₀
        (keptG (h.add p₀ none none none) r₀ p₀).events)))

/-- `StepX.shape` with the form of the revisit successor. -/
theorem StepN.shape' (hS : SchedSel M P pend next) {c c' : Config Q} (h : StepN M tie next c c')
    (hc : c.InvE M P) :
    ∃ e, next c.G = some e ∧ (AddLike c c' e ∨
      ∃ r, AddLike c (c.add e none none none) e ∧ (c.add e none none none).Inv Model.wfM P ∧
        RevGuard tie (c.add e none none none) r e ∧ RevShape (c.add e none none none) r e c' ∧
        e ∈ (c.add e none none none).G.events ∧
        (∀ r', (c.add e none none none).G.rf r' ≠ some (.snd e) ∧
          (c.add e none none none).G.mrf r' ≠ some (.w e)) ∧
        (∀ x ∈ (c.add e none none none).G.events, x ≠ e →
          (c.add e none none none).pos x < (c.add e none none none).pos e) ∧
        (r.IsRecv → c' = (c.add e none none none).revisitCfgS r e) ∧
        (r.IsRead → ∃ x wp, e.IsWriteOf x ∧ ValidPos (keptG (c.add e none none none) r e) x wp ∧
          c' = (c.add e none none none).revisitCfgW r e wp)) := by
  cases h with
  | @nr e src msrc out h => exact ⟨e, h.1, Or.inl (addLike_addN hS hc h.1 src msrc out)⟩
  | @nrW e x wp hn hx _ _ => exact ⟨e, hn, Or.inl (addLike_addAtN hS hc hn wp)⟩
  | @revS e r hn hS' hg hcons =>
    have ht := (hS.nextEv_of_next hn).1
    have hH := invS_iff.mp (guard_invS hc ht (Or.inl hS')).1
    obtain ⟨h1, h2, h3⟩ := add_facts hc ht
    refine ⟨e, hn, Or.inr ⟨r, addLike_addN hS hc hn none none none, hH, hg, revShapeS hH hg hS', h1,
      h2, h3, fun _ => rfl, fun hRd => ?_⟩⟩
    exfalso
    rcases hg.target with ⟨hR, -⟩ | ⟨x, -, hw⟩
    · exact hRd.not_isRecv hR
    · exact hw.isWrite.not_isSend hS'
  | @revW e r x wp hn hx hg hv hcons =>
    have ht := (hS.nextEv_of_next hn).1
    have hH := invS_iff.mp (guard_invS hc ht (Or.inr hx.isWrite)).1
    obtain ⟨h1, h2, h3⟩ := add_facts hc ht
    refine ⟨e, hn, Or.inr ⟨r, addLike_addN hS hc hn none none none, hH, hg,
      revShapeW hH hg hx h1 wp, h1, h2, h3, fun hR => ?_, fun _ => ⟨x, wp, hx, hv, rfl⟩⟩⟩
    exfalso
    rcases hg.target with ⟨-, hm⟩ | ⟨y, hy, -⟩
    · exact hx.isWrite.not_isSend hm.isSend
    · exact hy.isRead.not_isRecv hR

/-- The main part of Case 2 (Must's `case2_tau` after the switching step): the replay base is
`G_p` (with `co`), the replay, and the forced write position. -/
theorem tau_main (hS : SchedSel M P pend next) (hT : TieQ9E M tie)
    {c d : Config Q} {Gt : Graph Q} {r₀ p₀ : Ev Q}
    {πs : List (Config Q)} (hx : CtxN M P next J c Gt r₀ p₀) (hπ : StepSeqN M tie next c πs d) {j : ℕ}
    (hj : j ≤ πs.length) (hsub : Sub Gt (pt c πs j).G)
    (hfrz : ∀ m ≤ j, Frozen c.order.length c (pt c πs m))
    (hJ : ∀ m, 1 ≤ m → m ≤ j → c.order ++ [r₀] <+: (pt c πs m).order)
    {i : ℕ} (hi1 : 1 ≤ i) (hij : i + 1 ≤ j)
    (hA : AddLike (pt c πs i) ((pt c πs i).add p₀ none none none) p₀)
    (hH : ((pt c πs i).add p₀ none none none).Inv Model.wfM P)
    (hg : RevGuard tie ((pt c πs i).add p₀ none none none) r₀ p₀)
    (hR : RevShape ((pt c πs i).add p₀ none none none) r₀ p₀ (pt c πs (i + 1)))
    (he : p₀ ∈ ((pt c πs i).add p₀ none none none).G.events)
    (hread : ∀ r', ((pt c πs i).add p₀ none none none).G.rf r' ≠ some (.snd p₀) ∧
      ((pt c πs i).add p₀ none none none).G.mrf r' ≠ some (.w p₀))
    (hlast : ∀ x ∈ ((pt c πs i).add p₀ none none none).G.events, x ≠ p₀ →
      ((pt c πs i).add p₀ none none none).pos x < ((pt c πs i).add p₀ none none none).pos p₀) :
    ((pt c πs i).add p₀ none none none).base r₀ p₀ = (prefixExt c.G Gt p₀).events ∧
      Replay tie P (prefixExt c.G Gt p₀)
        (r₀ :: ((pt c πs i).add p₀ none none none).delList r₀ p₀) (pt c πs i).G ∧
      ∀ x wp, p₀.IsWriteOf x →
        pt c πs (i + 1) = ((pt c πs i).add p₀ none none none).revisitCfgW r₀ p₀ wp →
        ValidPos (keptG ((pt c πs i).add p₀ none none none) r₀ p₀) x wp →
        PosAgree ((keptG ((pt c πs i).add p₀ none none none) r₀ p₀).co x) p₀ wp
          ((Gt.co x).filter (fun z => decide (z ∈ insert p₀
            (keptG ((pt c πs i).add p₀ none none none) r₀ p₀).events))) := by
  have hd := hx.dom
  have hc := hd.inv
  have hGt : Gt.Wf := hd.pfx.wf'
  have hcGt : c.G.events ⊆ Gt.events := hd.pfx.events_subset
  have hr₀c := hx.r₀_not_mem_c₀
  have hp₀c := hx.nmem
  have hp₀Gt := hx.p₀_mem
  have hr₀Gt := hd.mem
  have hGpGt := hx.gp_right
  have hai := hπ.pt_inv hS hc (i := i) (by omega)
  have hbi := hπ.pt_inv hS hc (i := i + 1) (by omega)
  have hjw := (hπ.pt_inv hS hc hj).wf
  set a := pt c πs i with ha
  set b := pt c πs (i + 1) with hb
  set H := a.add p₀ none none none with hHdef
  set Gp := prefixExt c.G Gt p₀ with hGp
  have hp₀b : b.Prot p₀ := ⟨p₀, r₀, .refl, hR.bwRead hH hg⟩
  have hbw := (hR.bwRead hH hg).1
  -- from `b` on, `p₀` stays with its causal past
  have hseg : ∀ m, i + 1 ≤ m → m ≤ j → (∀ y, b.G.porf y p₀ ↔ (pt c πs m).G.porf y p₀) ∧
      (∀ y, (y = p₀ ∨ b.G.porf y p₀) → (pt c πs m).G.rf y = b.G.rf y ∧
        (pt c πs m).G.mrf y = b.G.mrf y ∧ (pt c πs m).G.nd y = b.G.nd y) ∧
      p₀ ∈ (pt c πs m).G.events := by
    intro m h1 h2
    obtain ⟨S, hS'⟩ := hπ.segment h1 (by omega)
    obtain ⟨h3, h4⟩ := hS'.prot_frozen hS hT hbi hp₀b
    exact ⟨h3, h4, (hS'.prot hS hT hbi hp₀b).2.1⟩
  have hporfGt : ∀ y, b.G.porf y p₀ ↔ Gt.porf y p₀ := fun y =>
    ((hseg j hij le_rfl).1 y).trans
      ⟨fun h' => hsub.porf_of hGt hjw h' hp₀Gt, fun h' => hsub.porf_to h'⟩
  -- positions: `c`, then `r₀`
  have hpreH : c.order ++ [r₀] <+: H.order := prefix_addLike hA (hJ i hi1 (by omega))
  have hcH : c.order <+: H.order := (List.prefix_append _ _).trans hpreH
  have hposr : H.pos r₀ = c.order.length := by
    have h1 := pos_lt_of_prefix hpreH (List.mem_append_right _ (List.mem_singleton_self r₀))
    have h2 := le_pos_of_prefix hcH (fun h' => hr₀c ((hc.mem r₀).mp h'))
    simp at h1
    omega
  -- the replay base is `G_p`
  have hbase : H.base r₀ p₀ = Gp.events := by
    ext x
    rw [mem_base, hGp, mem_prefixExt hcGt]
    constructor
    · rintro ⟨hxH, hxr, hxs, hxd⟩
      by_cases hxc : x ∈ c.order
      · exact Or.inl ((hc.mem x).mp hxc)
      · right
        have hle := le_pos_of_prefix hcH hxc
        have hne : H.pos x ≠ H.pos r₀ := fun h' =>
          hxr ((pos_inj ((hH.mem x).mpr hxH)).mp h')
        have hpx : H.G.porf x p₀ := by
          by_contra hn'
          exact hxd (mem_del.mpr ⟨hxH, hxs, by omega, hn'⟩)
        have := (hporfGt x).mp (porf_revisit_to_e hH hg hR he hpx)
        exact ⟨(hGt.mem_of_porf this).1, this⟩
    · rintro (hxc | ⟨-, hxp⟩)
      · have hxo : x ∈ c.order := (hc.mem x).mpr hxc
        have hxH : x ∈ H.G.events := (hH.mem x).mp (hcH.subset hxo)
        refine ⟨hxH, fun h' => hr₀c (h' ▸ hxc), fun h' => hp₀c (h' ▸ hxc), fun hd' => ?_⟩
        have h1 := pos_lt_of_prefix hcH hxo
        have h2 := (mem_del.mp hd').2.2.1
        omega
      · have hb' := (hporfGt x).mpr hxp
        have hxb := (hbi.wf.mem_of_porf hb').1
        obtain ⟨hxH, hxd⟩ := (hR.mem x).mp hxb
        refine ⟨hxH, ?_, ?_, hxd⟩
        · rintro rfl
          exact hbi.wf.porf_irrefl _ (hb'.tail (Or.inr hbw))
        · rintro rfl
          exact hbi.wf.porf_irrefl _ hb'
  have hGpH : ∀ x ∈ Gp.events, x ∈ H.G.events ∧ x ≠ p₀ := by
    intro x hx'
    rw [← hbase] at hx'
    obtain ⟨h1, -, h2, -⟩ := mem_base.mp hx'
    exact ⟨h1, h2⟩
  -- `G_p` is in every configuration from `a` to the end
  have hGpsub : ∀ m, i ≤ m → m ≤ j → Gp.events ⊆ (pt c πs m).G.events := by
    intro m h1 h2 x hx'
    have hmi := hπ.pt_inv hS hc (i := m) (by omega)
    rcases (mem_prefixExt hcGt).mp hx' with hxc | ⟨-, hxp⟩
    · exact (hfrz m h2).mem hc hmi hxc
    · have hb' := (hporfGt x).mpr hxp
      rcases Nat.lt_or_ge m (i + 1) with hm | hm
      · obtain rfl : m = i := by omega
        obtain ⟨hxH, hxp₀⟩ := hGpH x hx'
        rw [hA.events, Finset.mem_insert] at hxH
        exact hxH.resolve_left hxp₀
      · exact (hmi.wf.mem_of_porf (((hseg m hm h2).1 x).mp hb')).1
  -- sources and outcomes on `G_p` are those of `Gt`
  have hsrcs : ∀ x ∈ Gp.events, a.G.rf x = Gt.rf x ∧ a.G.mrf x = Gt.mrf x ∧
      a.G.nd x = Gt.nd x := by
    intro x hx'
    rcases (mem_prefixExt hcGt).mp hx' with hxc | ⟨-, hxp⟩
    · obtain ⟨h1, h2, h3⟩ := (hfrz i (by omega)).src hc hxc
      exact ⟨h1.trans (hd.pfx.rf_eq hxc), h2.trans (hd.pfx.mrf_eq hxc),
        h3.trans (hd.pfx.nd_eq hxc)⟩
    · have hb' := (hporfGt x).mpr hxp
      have hxb := (hbi.wf.mem_of_porf hb').1
      obtain ⟨-, hxp₀⟩ := hGpH x hx'
      have hxr : x ≠ r₀ := by
        rintro rfl
        exact hbi.wf.porf_irrefl _ (hb'.tail (Or.inr hbw))
      obtain ⟨h1, h2, h3⟩ := (hseg j hij le_rfl).2.1 x (Or.inr hb')
      have h4 := hsub.1 x (hGt.mem_of_porf hxp).1
      obtain ⟨h5, h6⟩ := hR.src x hxb hxr
      have h7 := hR.nd x hxb
      obtain ⟨h8, h9, h10⟩ := hA.src x hxp₀
      exact ⟨h8.symm.trans (h5.symm.trans (h1.symm.trans h4.2.1)),
        h9.symm.trans (h6.symm.trans (h2.symm.trans h4.2.2.1)),
        h10.symm.trans (h7.symm.trans (h3.symm.trans h4.2.2.2))⟩
  have hGpS : Sub Gp H.G := by
    refine ⟨fun x hx' => ?_, fun l => ?_⟩
    · obtain ⟨hxH, hxp₀⟩ := hGpH x hx'
      obtain ⟨h1, h2, h3⟩ := hA.src x hxp₀
      obtain ⟨h4, h5, h6⟩ := hsrcs x hx'
      exact ⟨hxH, h1.trans (h4.trans (hGpGt.rf_eq hx').symm),
        h2.trans (h5.trans (hGpGt.mrf_eq hx').symm), h3.trans (h6.trans (hGpGt.nd_eq hx').symm)⟩
    · have hHa : (H.G.co l).filter (fun z => decide (z ∈ Gp.events)) =
          (a.G.co l).filter (fun z => decide (z ∈ Gp.events)) := by
        show ((a.G.add p₀ none none none).co l).filter _ = _
        simp only [Graph.add]
        split_ifs
        · rw [List.filter_append]
          have : [p₀].filter (fun z => decide (z ∈ Gp.events)) = [] := by
            simp only [List.filter_cons, List.filter_nil]
            have : p₀ ∉ Gp.events := hx.p₀_not_mem
            simp [this]
          rw [this, List.append_nil]
        · rfl
      rw [hHa, ← hπ.co_persist hS hc (by omega) hj hGpsub l, hsub.co_filter hGpGt.events_subset l,
        ← hGpGt.co_eq l]
  have hgraph : H.G.restrict (H.base r₀ p₀) = Gp := by
    rw [hbase]
    exact (hGpS.eq_restrict hGpGt.wf.supp).symm
  -- the replay (`revCond_iff_replay`)
  have hrep := ((revCond_iff_replay hT hH he hg.kinds.2.1 hread hlast hg.mem hg.kinds.1
    hg.nporf).mp hg.cond).2
  have hrem : H.G.remove {p₀} = a.G := hai.wf.remove_add hA.idx
  rw [hgraph, hrem] at hrep
  refine ⟨hbase, hrep, fun x wp hW hbeq hvp => ?_⟩
  -- the forced write position
  have hbev : b.G.events = insert p₀ (keptG H r₀ p₀).events := by rw [hbeq]; rfl
  have hbco : b.G.co x = placeAfter ((keptG H r₀ p₀).co x) p₀ wp := by
    rw [hbeq]
    show (if p₀.IsWriteOf x then _ else _) = _
    rw [if_pos hW]
    rfl
  have hbE : ∀ m, i + 1 ≤ m → m ≤ j → b.G.events ⊆ (pt c πs m).G.events := by
    intro m h1 h2 y hy
    have hmi := hπ.pt_inv hS hc (i := m) (by omega)
    obtain ⟨hyH, hyd⟩ := (hR.mem y).mp hy
    by_cases hyp : y = p₀
    · subst hyp
      exact (hseg m h1 h2).2.2
    by_cases hyr : y = r₀
    · subst hyr
      exact (hmi.mem y).mp ((hJ m (by omega) h2).subset (by simp))
    · exact hGpsub m (by omega) h2 (hbase ▸ mem_base.mpr ⟨hyH, hyr, hyp, hyd⟩)
  have hbGt : b.G.events ⊆ Gt.events := by
    intro y hy
    obtain ⟨hyH, hyd⟩ := (hR.mem y).mp hy
    by_cases hyp : y = p₀
    · exact hyp ▸ hp₀Gt
    by_cases hyr : y = r₀
    · exact hyr ▸ hr₀Gt
    · exact hGpGt.events_subset (hbase ▸ mem_base.mpr ⟨hyH, hyr, hyp, hyd⟩)
  refine ⟨?_, ?_⟩
  · cases wp with
    | init => trivial
    | w p => exact hvp
  · rw [← hbco, ← hbev]
    have hself : (b.G.co x).filter (fun z => decide (z ∈ b.G.events)) = b.G.co x :=
      List.filter_eq_self.mpr fun z hz => by simp [hbi.wf.co_sub hz]
    have hsubb : Sub Gt (pt c πs j).G := hsub
    rw [← hself, ← hπ.co_persist hS hc hij hj hbE x]
    refine (Sub.co_filter (X := Gt) hsubb ?_ x).trans rfl
    exact hbGt

/-- **Case 2 of the forcing argument** (Must's `case2_tau`). -/
theorem case2_tau (hS : SchedSel M P pend next) (hT : TieQ9E M tie)
    {c d : Config Q} {Gt : Graph Q} {r₀ p₀ : Ev Q}
    {πs : List (Config Q)} (hx : CtxN M P next J c Gt r₀ p₀) (h : StepSeqN M tie next c πs d) {j : ℕ}
    (hj : j ≤ πs.length) (hsub : Sub Gt (pt c πs j).G) :
    ∃ i, i < j ∧ TauFacts M tie P next c Gt r₀ p₀ (pt c πs i) (pt c πs (i + 1)) := by
  have hd := hx.dom
  have hc := hd.inv
  have hcGt : c.G.events ⊆ Gt.events := hd.pfx.events_subset
  have hr₀c := hx.r₀_not_mem_c₀
  have hp₀c := hx.nmem
  have hfin : ∀ x ∈ c.G.events, (pt c πs j).G.rf x = c.G.rf x ∧
      (pt c πs j).G.mrf x = c.G.mrf x := fun x hx' =>
    ⟨(hsub.1 x (hcGt hx')).2.1.trans (hd.pfx.rf_eq hx').symm,
      (hsub.1 x (hcGt hx')).2.2.1.trans (hd.pfx.mrf_eq hx').symm⟩
  have hfrz := frozen_upto hS hT hc h hj hfin
  have hj1 : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with rfl | h'
    · exact absurd (hsub.1 r₀ hd.mem).1 hr₀c
    · exact h'
  obtain ⟨-, hev1, -, hJ⟩ := next_after_frozen hS hT hc h hj1 hj hfin hd.next
  have hJ' : ∀ m, 1 ≤ m → m ≤ j → c.order ++ [r₀] <+: (pt c πs m).order :=
    fun m h1 h2 => (hJ m h1 h2).1
  let Qp : ℕ → Prop := fun k => (pt c πs (k + 1)).G.rf r₀ = some (.snd p₀) ∨
    (pt c πs (k + 1)).G.mrf r₀ = some (.w p₀)
  have hQ0 : ¬ Qp 0 := by
    intro hq
    have h1w := (h.pt_inv hS hc (i := 1) (by omega)).wf
    obtain ⟨hp, -, -, -, -⟩ := h1w.reads_kind hq
    rw [hev1, Finset.mem_insert] at hp
    rcases hp with hp | hp
    · exact hx.p₀_ne_r₀ hp
    · exact hp₀c hp
  have hQj : Qp (j - 1) := by
    simp only [Qp]
    rw [show j - 1 + 1 = j by omega]
    rcases hx.src with h' | h'
    · exact Or.inl ((hsub.1 r₀ hd.mem).2.1.trans h')
    · exact Or.inr ((hsub.1 r₀ hd.mem).2.2.1.trans h')
  obtain ⟨k, hk, hnq, hq⟩ := Must.exists_switch Qp hQ0 hQj
  refine ⟨k + 1, by omega, ?_⟩
  have hiπ : k + 1 < πs.length := by omega
  have hai := h.pt_inv hS hc (i := k + 1) (by omega)
  have hbi := h.pt_inv hS hc (i := k + 1 + 1) (by omega)
  have hstep := h.step' hiπ
  have hr₀a : r₀ ∈ (pt c πs (k + 1)).G.events :=
    (hai.mem r₀).mp ((hJ' (k + 1) (by omega) (by omega)).subset (by simp))
  simp only [Qp] at hnq hq
  have hfr : ∀ x ∈ c.G.events, (pt c πs (k + 1)).G.rf x = c.G.rf x ∧
      (pt c πs (k + 1)).G.mrf x = c.G.mrf x := fun x hx' =>
    ⟨((hfrz (k + 1) (by omega)).src hc hx').1, ((hfrz (k + 1) (by omega)).src hc hx').2.1⟩
  obtain ⟨e', hn', hA | ⟨r', hA, hH, hg, hR, he, hread, hlast, hSf, hWf⟩⟩ := hstep.shape' hS hai
  · exfalso
    have hr₀e : r₀ ≠ e' := fun h' => hA.nmem (h' ▸ hr₀a)
    obtain ⟨h1, h2, -⟩ := hA.src r₀ hr₀e
    rw [h1, h2] at hq
    exact hnq hq
  · have hrr : r' = r₀ := by
      by_contra hne
      have hr₀b : r₀ ∈ (pt c πs (k + 1 + 1)).G.events := (hbi.wf.reads_kind hq).2.1
      obtain ⟨h1, h2⟩ := hR.src r₀ hr₀b (Ne.symm hne)
      obtain ⟨h3, h4, -⟩ := hA.src r₀ (fun h' => hA.nmem (h' ▸ hr₀a))
      rw [h1, h2, h3, h4] at hq
      exact hnq hq
    subst hrr
    have hep : p₀ = e' := by
      refine hR.rsrc p₀ ?_
      rcases hq with hq | hq
      · exact Or.inl ⟨(hbi.wf.rf_some hq).1, hq⟩
      · exact Or.inr ⟨(hbi.wf.mrf_some hq).1, hq⟩
    subst hep
    obtain ⟨hbase, hrep, hpos⟩ := tau_main hS hT hx h hj hsub hfrz hJ' (i := k + 1) (by omega)
      (by omega) hA hH hg hR he hread hlast
    refine ⟨hn', hg, hbase, hrep, hfr, hai, hH, hSf, fun hRd => ?_⟩
    obtain ⟨x, wp, hW, hv, hbeq⟩ := hWf hRd
    exact ⟨x, wp, hW, hbeq, hpos x wp hW hbeq hv⟩

/-! ### Helpers for the loop (Must's `sub_of_tau`, `prefix_delList`, `loopInv_mem_iff`) -/

/-- A deferred list that is a prefix of `r₀ :: Deleted` gives a target contained in `h`. -/
theorem prefix_of_tau (hT : TieQ9E M tie)
    {c₀ : Config Q} {Gt : Graph Q} {r₀ p₀ : Ev Q}
    {h cτ : Config Q} (hx : CtxN M P next J c₀ Gt r₀ p₀) (tau : TauFacts M tie P next c₀ Gt r₀ p₀ h cτ)
    {A' : List (Ev Q)} {X' : Graph Q}
    (hX' : maxCompletion tie P (prefixExt c₀.G Gt p₀) A' = some X')
    (hpre : A' <+: r₀ :: (h.add p₀ none none none).delList r₀ p₀) : X'.IsPrefixOf h.G := by
  obtain ⟨L₂, hL⟩ := hpre
  have hrep := tau.replay
  rw [← hL] at hrep
  obtain ⟨Z, h1, h2⟩ := Replay.split hrep
  have hGp := hx.gp_right
  have hZ : Z = X' := replay_detN hT hGp.wf h1 (maxCompletion_replay hX')
  subst hZ
  obtain ⟨hZw, hZE, -⟩ := Replay.pre hT hGp.wf hGp.exec h1
  exact (Replay.pre hT hZw hZE h2).2.2

/-- A deferred list that is a prefix of `r₀ :: Deleted` gives a target contained in `h`. -/
theorem sub_of_tau (hT : TieQ9E M tie)
    {c₀ : Config Q} {Gt : Graph Q} {r₀ p₀ : Ev Q}
    {h cτ : Config Q} (hx : CtxN M P next J c₀ Gt r₀ p₀) (tau : TauFacts M tie P next c₀ Gt r₀ p₀ h cτ)
    {A' : List (Ev Q)} {X' : Graph Q}
    (hX' : maxCompletion tie P (prefixExt c₀.G Gt p₀) A' = some X')
    (hpre : A' <+: r₀ :: (h.add p₀ none none none).delList r₀ p₀) : Sub X' h.G :=
  (prefix_of_tau hT hx tau hX' hpre).sub tau.inv.wf.supp

/-- A deferred list is a prefix of `r₀ :: Deleted` when it is the filter of a prefix `L` of the
order of `h` by membership in `Deleted ∪ {r₀}`. -/
theorem prefix_delList {c₀ : Config Q} {Gt : Graph Q} {r₀ p₀ : Ev Q} {h cτ : Config Q}
    (hx : CtxN M P next J c₀ Gt r₀ p₀) (tau : TauFacts M tie P next c₀ Gt r₀ p₀ h cτ)
    {L A' : List (Ev Q)} (hL : L <+: h.order)
    (hiff : ∀ x ∈ L, x ∈ insert r₀ ((h.add p₀ none none none).del r₀ p₀) ↔ x ∈ A')
    (hfilt : L.filter (fun x => decide (x ∈ A')) = A') :
    A' <+: r₀ :: (h.add p₀ none none none).delList r₀ p₀ := by
  set H := h.add p₀ none none none with hHdef
  rw [cons_delList tau.hinv tau.guard.mem]
  obtain ⟨R, hR⟩ := hL
  have hHo : H.order = L ++ (R ++ [p₀]) := by
    simp only [H, Config.add, ← hR, List.append_assoc]
  rw [hHo, List.filter_append]
  have : L.filter (fun x => decide (x ∈ insert r₀ (H.del r₀ p₀))) = A' := by
    rw [← hfilt]
    exact List.filter_congr fun x hx' => by simp only [hiff x hx']
  rw [this]
  exact List.prefix_append _ _

/-- Membership in `Deleted ∪ {r₀}` of an event of a loop state is membership in the deferred
list. -/
theorem loopInv_mem_iff {c₀ : Config Q} {Gt : Graph Q} {r₀ p₀ : Ev Q} {c h cτ : Config Q}
    {A : List (Ev Q)} {X : Graph Q} (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) (tau : TauFacts M tie P next c₀ Gt r₀ p₀ h cτ)
    (hch : c.order <+: h.order) {x : Ev Q} (hxc : x ∈ c.order) :
    x ∈ insert r₀ ((h.add p₀ none none none).del r₀ p₀) ↔ x ∈ A := by
  have hxH : x ∈ (h.add p₀ none none none).G.events :=
    Finset.mem_insert_of_mem ((tau.inv.mem x).mp (hch.subset hxc))
  rw [mem_insert_del_iff hxH (Ne.symm hx.p₀_ne_r₀), tau.base]
  have hxcE := (hI.inv.mem x).mp hxc
  constructor
  · rintro ⟨h1, -⟩
    rcases (hI.mem_X).mp (hI.pfx.events_subset hxcE) with h' | h'
    · exact absurd h' h1
    · exact h'
  · intro hA
    exact ⟨hI.disj x hA, fun h' => hI.np₀ (h' ▸ hxcE)⟩

/-- The same for the first state of the loop, `c₀` with `A = []`. -/
theorem init_mem_iff {c₀ : Config Q} {Gt : Graph Q} {r₀ p₀ : Ev Q} {h cτ : Config Q}
    (hx : CtxN M P next J c₀ Gt r₀ p₀) (tau : TauFacts M tie P next c₀ Gt r₀ p₀ h cτ)
    (hch : c₀.order <+: h.order) {x : Ev Q} (hxc : x ∈ c₀.order) :
    x ∈ insert r₀ ((h.add p₀ none none none).del r₀ p₀) ↔ x ∈ ([] : List (Ev Q)) := by
  have hxH : x ∈ (h.add p₀ none none none).G.events :=
    Finset.mem_insert_of_mem ((tau.inv.mem x).mp (hch.subset hxc))
  rw [mem_insert_del_iff hxH (Ne.symm hx.p₀_ne_r₀), tau.base]
  simp only [List.not_mem_nil, iff_false, not_and, not_not]
  exact fun h' => absurd (hx.gp_left.events_subset ((hx.dom.inv.mem x).mp hxc)) h'

/-! ### The forcing argument -/

/-- Must's `ForcedCall`. -/
def ForcedCall (M : ModelX Q) (tie : Tie Q) (P : Program Q) (next : Graph Q → Option (Ev Q))
    (J : Config Q → Prop) (c : Config Q) (Gt : Graph Q)
    (S : List (Config Q)) : Prop :=
  ∀ (πs : List (Config Q)) (d : Config Q), StepSeqN M tie next c πs d →
    ∀ j ≤ πs.length, Sub Gt (pt c πs j).G → S <+: πs ∧ S.length ≤ j

/-- Must's `ForcedLoop` (the frozen hypothesis with memory sources). -/
def ForcedLoop (M : ModelX Q) (tie : Tie Q) (P : Program Q) (next : Graph Q → Option (Ev Q))
    (J : Config Q → Prop) (Gp : Graph Q) (p₀ : Ev Q)
    (c : Config Q) (A : List (Ev Q)) (S : List (Config Q)) (cL : Config Q) : Prop :=
  ∀ (c₀ : Config Q) (Gt : Graph Q) (r₀ : Ev Q), CtxN M P next J c₀ Gt r₀ p₀ →
    Gp = prefixExt c₀.G Gt p₀ →
    ((A = [] ∧ c = c₀) ∨ ∃ X, LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) →
    ∀ (πs : List (Config Q)) (d : Config Q), StepSeqN M tie next c πs d →
    ∀ jh < πs.length, TauFacts M tie P next c₀ Gt r₀ p₀ (pt c πs jh) (pt c πs (jh + 1)) →
      (∀ x ∈ c.G.events, (pt c πs jh).G.rf x = c.G.rf x ∧ (pt c πs jh).G.mrf x = c.G.mrf x) →
      S = πs.take jh ∧ cL = pt c πs jh

/-- Must's `Forced`. -/
def Forced (M : ModelX Q) (tie : Tie Q) (P : Program Q) (next : Graph Q → Option (Ev Q))
    (J : Config Q → Prop) :
    Task Q → List (Config Q) → Config Q → Prop
  | .call c Gt, S, _ => ∀ e, CallDomN M P next J c Gt e → ForcedCall M tie P next J c Gt S
  | .loop Gp p₀ c A, S, cL => ForcedLoop M tie P next J Gp p₀ c A S cL

/-- Moving the revisit index of a frozen path past a completed call (from Must's `loop_continue`). -/
theorem loop_shift {c₀ : Config Q} {Gt : Graph Q} {r₀ p₀ : Ev Q} {c c₁ d : Config Q}
    {X : Graph Q} {S₁ πs : List (Config Q)}
    (hπ : StepSeqN M tie next c (S₁ ++ πs) d) (hpath : StepSeqN M tie next c S₁ c₁)
    (hpfx : Pfx M P c₁.G X) {jh : ℕ} (hl : S₁.length ≤ jh) (hjh : jh < (S₁ ++ πs).length)
    (tau : TauFacts M tie P next c₀ Gt r₀ p₀ (pt c (S₁ ++ πs) jh) (pt c (S₁ ++ πs) (jh + 1)))
    (hsubX : Sub X (pt c (S₁ ++ πs) jh).G) :
    ∃ jh', jh = S₁.length + jh' ∧ jh' < πs.length ∧ StepSeqN M tie next c₁ πs d ∧
      TauFacts M tie P next c₀ Gt r₀ p₀ (pt c₁ πs jh') (pt c₁ πs (jh' + 1)) ∧
      (∀ x ∈ c₁.G.events, (pt c₁ πs jh').G.rf x = c₁.G.rf x ∧
        (pt c₁ πs jh').G.mrf x = c₁.G.mrf x) ∧
      pt c (S₁ ++ πs) jh = pt c₁ πs jh' ∧ S₁ ++ πs.take jh' = (S₁ ++ πs).take jh := by
  have hc₁ : pt c (S₁ ++ πs) S₁.length = c₁ := by
    rw [pt_eq (by simp)]
    exact hpath.getElem_of_prefix (List.prefix_append _ _)
  have hπ' : StepSeqN M tie next c₁ πs d := by
    have := hπ.drop (i := S₁.length) (by simp)
    rw [← pt_eq (by simp), hc₁] at this
    simpa using this
  obtain ⟨jh', rfl⟩ : ∃ jh', jh = S₁.length + jh' := ⟨jh - S₁.length, by omega⟩
  have hjh' : jh' < πs.length := by simp at hjh; omega
  rw [pt_append hc₁ hjh'.le, show S₁.length + jh' + 1 = S₁.length + (jh' + 1) by omega,
    pt_append hc₁ hjh'] at tau
  rw [pt_append hc₁ hjh'.le] at hsubX
  have hfrz : ∀ x ∈ c₁.G.events, (pt c₁ πs jh').G.rf x = c₁.G.rf x ∧
      (pt c₁ πs jh').G.mrf x = c₁.G.mrf x := fun x hx' =>
    ⟨(hsubX.1 x (hpfx.events_subset hx')).2.1.trans (hpfx.rf_eq hx').symm,
      (hsubX.1 x (hpfx.events_subset hx')).2.2.1.trans (hpfx.mrf_eq hx').symm⟩
  refine ⟨jh', rfl, hjh', hπ', tau, hfrz, pt_append hc₁ hjh'.le, ?_⟩
  rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Must's `loop_continue`. -/
theorem loop_continue {c₀ : Config Q} {Gt : Graph Q} {r₀ p₀ : Ev Q} {c c₁ c₂ d : Config Q}
    {A' : List (Ev Q)} {X : Graph Q} {S₁ S₂ πs : List (Config Q)} (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (hπ : StepSeqN M tie next c (S₁ ++ πs) d) (hpath : StepSeqN M tie next c S₁ c₁)
    (hpfx : Pfx M P c₁.G X) (hI₁ : LoopInvN M tie P J c₀ Gt r₀ p₀ c₁ A' X)
    {jh : ℕ} (hl : S₁.length ≤ jh) (hjh : jh < (S₁ ++ πs).length)
    (tau : TauFacts M tie P next c₀ Gt r₀ p₀ (pt c (S₁ ++ πs) jh) (pt c (S₁ ++ πs) (jh + 1)))
    (hsubX : Sub X (pt c (S₁ ++ πs) jh).G)
    (ih₂ : ForcedLoop M tie P next J (prefixExt c₀.G Gt p₀) p₀ c₁ A' S₂ c₂) :
    S₁ ++ S₂ = (S₁ ++ πs).take jh ∧ c₂ = pt c (S₁ ++ πs) jh := by
  obtain ⟨jh', -, hjh', hπ', tau', hfrz, hpt, htake⟩ := loop_shift hπ hpath hpfx hl hjh tau hsubX
  obtain ⟨h1, h2⟩ := ih₂ c₀ Gt r₀ hx rfl (Or.inr ⟨X, hI₁⟩) πs d hπ' jh' hjh' tau' hfrz
  exact ⟨by rw [h1]; exact htake, by rw [h2, hpt]⟩

/-- The event added by a step is in the successor. -/
theorem StepN.next_mem (hS : SchedSel M P pend next) {a b : Config Q} {e : Ev Q} (h : StepN M tie next a b) (ha : a.InvE M P)
    (hn : next a.G = some e) : e ∈ b.G.events := by
  obtain ⟨e', hn', hA | ⟨r, -, -, -, hR, he, -⟩⟩ := h.shape hS ha
  · cases Option.some.inj (hn.symm.trans hn')
    rw [hA.events]
    exact Finset.mem_insert_self _ _
  · cases Option.some.inj (hn.symm.trans hn')
    exact (hR.mem e).mpr ⟨he, fun h' => (mem_del.mp h').2.1 rfl⟩

/-- The break of the loop happens at the revisit: if the producer is next in a loop state, the
revisit on a frozen path from it is at index `0` (the break case of Must's `getNext_forced`). -/
theorem brk_forced (hS : SchedSel M P pend next) (hT : TieQ9E M tie) {c₀ : Config Q}
    {Gt : Graph Q} {r₀ p₀ : Ev Q} {c : Config Q} {A : List (Ev Q)} {X : Graph Q}
    (hx : CtxN M P next J c₀ Gt r₀ p₀) (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X)
    (hn : next c.G = some p₀) {πs : List (Config Q)} {d : Config Q}
    (hπ : StepSeqN M tie next c πs d) {jh : ℕ} (hjh : jh < πs.length)
    (tau : TauFacts M tie P next c₀ Gt r₀ p₀ (pt c πs jh) (pt c πs (jh + 1)))
    (hfrz : ∀ x ∈ c.G.events, (pt c πs jh).G.rf x = c.G.rf x ∧ (pt c πs jh).G.mrf x = c.G.mrf x) :
    jh = 0 := by
  have hcX := hI.eq_of_brk hS hT hx hn
  have hGpc : (prefixExt c₀.G Gt p₀).events ⊆ c.G.events := by
    rw [hcX]
    exact (hI.gp_pfx hT hx).events_subset
  have hc := hI.inv
  by_contra hne
  have hjh1 : 1 ≤ jh := Nat.pos_of_ne_zero hne
  have hA18 := no_revisit_of_prefix'N hS hT hc (hπ.segment_take hjh.le) hfrz
  have hs₁ : p₀ ∈ (pt c πs 1).G.events := (hπ.step' (i := 0) (by omega)).next_mem hS hc hn
  have hsh : p₀ ∉ (pt c πs jh).G.events :=
    tau.inv.wf.not_mem_of_idx_eq_cnt (P.idx_of_nextEv ((hS.nextEv_of_next tau.next).1))
  let Qp : ℕ → Prop := fun k => p₀ ∉ (pt c πs (k + 1)).G.events
  have hQ0 : ¬ Qp 0 := fun h' => h' hs₁
  have hQj : Qp (jh - 1) := by
    simp only [Qp]
    rw [show jh - 1 + 1 = jh by omega]
    exact hsh
  obtain ⟨k, hk, hnq, hq⟩ := Must.exists_switch Qp hQ0 hQj
  simp only [Qp, not_not] at hnq hq
  have hkπ : k + 1 < πs.length := by omega
  have hai := hπ.pt_inv hS hc (i := k + 1) (by omega)
  have hbi := hπ.pt_inv hS hc (i := k + 1 + 1) (by omega)
  have hstep := hπ.step' hkπ
  obtain ⟨S₂, hS₂⟩ := hπ.segment (i := k + 1 + 1) (k := jh) (by omega) hjh.le
  have hck : c.order <+: (pt c πs (k + 1)).order :=
    (hA18 _ (StepSeqN.pt_mem_take (by omega) (by omega) hjh.le)).1
  obtain ⟨e', -, hA | ⟨r', hA, hH, hg, hR, -, -, -⟩⟩ := hstep.shape hS hai
  · rw [hA.events] at hq
    exact hq (Finset.mem_insert_of_mem hnq)
  · have hprot : (pt c πs (k + 1 + 1)).Prot e' := ⟨e', r', .refl, hR.bwRead hH hg⟩
    obtain ⟨-, he'h, hph⟩ := hS₂.prot hS hT hbi hprot
    have ht₂ := (hS.nextEv_of_next tau.next).1
    obtain ⟨-, hreadj, -⟩ := add_facts tau.inv ht₂
    have hphH := (addLike_addN hS tau.inv tau.next none none none).prot tau.inv hph
    have hnd := prot_not_del tau.hinv tau.guard hreadj hphH
    have hne'r : e' ≠ r₀ := fun h' => not_prot_r tau.hinv tau.guard hreadj (h' ▸ hphH)
    have he'base : e' ∈ ((pt c πs jh).add p₀ none none none).base r₀ p₀ :=
      mem_base.mpr ⟨Finset.mem_insert_of_mem he'h, hne'r, fun h' => hsh (h' ▸ he'h), hnd⟩
    rw [tau.base] at he'base
    exact hA.nmem ((hai.mem e').mp (hck.subset ((hc.mem e').mpr (hGpc he'base))))

/-- **The forcing theorem** (Must's `getNext_forced`, A.19), mixed: every derivation of
Algorithm 2 is forced, including the write position of a non-revisit write (Case 1) and of a
revisiting write (`case2W`). -/
theorem getNext_forced (hS : SchedSel M P pend next) (hJp : JPres M tie P next J)
    (hD : DeferCons M tie P next J) (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n) {t : Task Q}
    {S : List (Config Q)} {cL : Config Q} (h : GetNextN M tie P next t S cL) : Forced M tie P next J t S cL := by
  induction h with
  | @case1 c c' Gt hs hpf =>
    intro e₁ hd πs d hπ j hj hsub
    obtain ⟨h1, h2⟩ := forced_case1 hS hT hd hs hpf hπ hj hsub
    exact ⟨h1, by simpa using h2⟩
  | @case2S c Gt r₀ s₀ S c₁ hn hnt hR hs hloop ih =>
    intro e₁ hd πs d hπ j hj hsub
    have he₁ : e₁ = r₀ := Option.some.inj (hd.next.symm.trans hn)
    subst he₁
    have hs₀c : s₀ ∉ c.G.events := fun h' => hnt (by
      obtain ⟨c', h1, -, -, h4⟩ := next_prefix_case1X (hS) hd.pfx hn hd.mem
        (fun s hs' => by rw [hs] at hs'; cases hs'; exact h')
        (fun w hw => absurd hR (hd.pfx.wf'.mrf_some hw).2.not_isRecv)
      exact ⟨c', h1, h4⟩)
    have hx : CtxN M P next J c Gt e₁ s₀ := ⟨hd, Or.inl hs, hs₀c⟩
    obtain ⟨i, hij, tau⟩ := case2_tau hS hT hx hπ hj hsub
    have hiπ : i < πs.length := by omega
    have ih' : ForcedLoop M tie P next J (prefixExt c.G Gt s₀) s₀ c [] S c₁ := ih
    obtain ⟨h1, h2⟩ := ih' c Gt e₁ hx rfl (Or.inl ⟨rfl, rfl⟩) πs d hπ i hiπ tau tau.frozen
    subst h1 h2
    rw [← tau.stepS hR, take_succ_pt hiπ]
    exact ⟨List.take_prefix _ _, by simp; omega⟩
  | @case2W c Gt r₀ w₀ x wp S c₁ hn hnt hRd hs hxw hloop hpa ih =>
    intro e₁ hd πs d hπ j hj hsub
    have he₁ : e₁ = r₀ := Option.some.inj (hd.next.symm.trans hn)
    subst he₁
    have hw₀c : w₀ ∉ c.G.events := fun h' => hnt (by
      obtain ⟨c', h1, -, -, h4⟩ := next_prefix_case1X (hS) hd.pfx hn hd.mem
        (fun s hs' => absurd (hd.pfx.wf'.rf_some hs').2 hRd.not_isRecv)
        (fun w hw => by rw [hs] at hw; cases hw; exact h')
      exact ⟨c', h1, h4⟩)
    have hx : CtxN M P next J c Gt e₁ w₀ := ⟨hd, Or.inr hs, hw₀c⟩
    obtain ⟨i, hij, tau⟩ := case2_tau hS hT hx hπ hj hsub
    have hiπ : i < πs.length := by omega
    have ih' : ForcedLoop M tie P next J (prefixExt c.G Gt w₀) w₀ c [] S c₁ := ih
    obtain ⟨h1, h2⟩ := ih' c Gt e₁ hx rfl (Or.inl ⟨rfl, rfl⟩) πs d hπ i hiπ tau tau.frozen
    subst h1 h2
    obtain ⟨x', wp', hW', hbeq, hpa'⟩ := tau.stepW hRd
    have hxx : x' = x := hW'.loc_eq hxw
    subst hxx
    have hwp : wp = wp' := PosAgree.unique (keptG_not_mem_co x') hpa hpa'
    subst hwp
    rw [← hbeq, take_succ_pt hiπ]
    exact ⟨List.take_prefix _ _, by simp; omega⟩
  | @brk Gp p₀ c A hn ht =>
    intro c₀ Gt r₀ hx hGp hst πs d hπ jh hjh tau hfrz
    subst hGp
    rcases hst with ⟨-, rfl⟩ | ⟨X, hI⟩
    · exact absurd (Option.some.inj (hx.dom.next.symm.trans hn)) (Ne.symm hx.p₀_ne_r₀)
    exact ⟨by simp [brk_forced hS hT hx hI hn hπ hjh tau hfrz],
      by rw [brk_forced hS hT hx hI hn hπ hjh tau hfrz]; rfl⟩
  | @good Gp p₀ c A e X S₁ c₁ S₂ c₂ hn hne ht hX h₁ h₂ ih₁ ih₂ =>
    intro c₀ Gt r₀ hx hGp hst πs d hπ jh hjh tau hfrz
    subst hGp
    have heGp : e ∈ (prefixExt c₀.G Gt p₀).events := ht.2.resolve_right hne
    rcases hst with ⟨-, rfl⟩ | ⟨X₀, hI⟩
    · have : e = r₀ := Option.some.inj (hn.symm.trans hx.dom.next)
      exact absurd (this ▸ heGp) hx.r₀_not_mem
    have hX₀ : X₀ = X := Option.some.inj (hI.mc.symm.trans hX)
    subst hX₀
    have hc := hI.inv
    have hdom : CallDomN M P next J c X₀ e := ⟨hc, hI.pfx, hn, (hI.gp_pfx hT hx).events_subset heGp, hI.good, (hS.nextEv_of_next hn).1⟩
    have hjh1 : 1 ≤ jh := by
      rcases Nat.eq_zero_or_pos jh with rfl | h'
      · exact absurd (Option.some.inj (hn.symm.trans tau.next)) hne
      · exact h'
    have hcpre := prefix_next_of_frozen hS hT hc hπ hjh1 hjh.le hfrz hn
    have hcpre' : c.order <+: (pt c πs jh).order := (List.prefix_append _ _).trans hcpre
    have hsubX : Sub X₀ (pt c πs jh).G :=
      sub_of_tau hT hx tau hX (prefix_delList hx tau hcpre'
        (fun x hxc => loopInv_mem_iff hx hI tau hcpre' hxc) hI.filt)
    have ih₁' : ForcedCall M tie P next J c X₀ S₁ := ih₁ e hdom
    obtain ⟨⟨πs', rfl⟩, hl₁⟩ := ih₁' πs d hπ jh hjh.le hsubX
    have hspec := getNext_specN hS hJp hD hT hb hdom h₁
    have hI₁ : LoopInvN M tie P J c₀ Gt r₀ p₀ c₁ A X₀ :=
      loopInvN_of_call hS hJp hx hc hI.good hI.nodup hI.sub hI.disj hI.filt hI.base
        (hI.ord.trans (List.prefix_append _ _)) hn (Or.inl ⟨rfl, heGp⟩) hI.head
        (fun h' => hI.np₀ (hI.sub _ h')) hI.mc hspec
    exact loop_continue hx hπ hspec.path hspec.pfx hI₁ hl₁ hjh tau hsubX ih₂
  | @defer Gp p₀ c A e X S₁ c₁ S₂ c₂ hn hnt hX h₁ h₂ ih₁ ih₂ =>
    intro c₀ Gt r₀ hx hGp hst πs d hπ jh hjh tau hfrz
    subst hGp
    have heX : e ∈ X.events := by
      rw [(maxCompletion_replay hX).events]
      simp
    obtain ⟨hc, hJc, heGp, hes, hcX, hmem, hfilt0, hI₁⟩ : c.InvE M P ∧ J c ∧
        e ∉ (prefixExt c₀.G Gt p₀).events ∧ e ≠ p₀ ∧ Pfx M P c.G X ∧
        (∀ x, c.order <+: (pt c πs jh).order → x ∈ c.order →
          (x ∈ insert r₀ (((pt c πs jh).add p₀ none none none).del r₀ p₀) ↔ x ∈ A)) ∧
        c.order.filter (fun x => decide (x ∈ A)) = A ∧
        (∀ (hspec : CallSpecN M tie P next c X e S₁ c₁),
          LoopInvN M tie P J c₀ Gt r₀ p₀ c₁ (A ++ [e]) X) := by
      rcases hst with ⟨rfl, rfl⟩ | ⟨X₀, hI⟩
      · have he : e = r₀ := Option.some.inj (hn.symm.trans hx.dom.next)
        subst he
        refine ⟨hx.dom.inv, hx.dom.good, hx.r₀_not_mem, Ne.symm hx.p₀_ne_r₀,
          hx.gp_left.trans (hx.first_defer hS hT hX),
          fun x hch hxc => init_mem_iff hx tau hch hxc, by simp, fun hspec => ?_⟩
        exact loopInvN_of_call hS hJp hx hx.dom.inv hx.dom.good List.nodup_nil (by simp) (by simp) (by simp)
          hx.dom.inv.wf.isPrefixOf_refl (List.prefix_refl _) hn (Or.inr ⟨rfl, hx.r₀_not_mem⟩)
          ⟨[], rfl⟩ (by simpa using hx.p₀_ne_r₀) hX hspec
      · obtain ⟨h1, h2, -, Y, hY, hXY, -⟩ := hI.defer_facts hS hD hT hx hn hnt
        have hYX : Y = X := Option.some.inj (hY.symm.trans hX)
        subst hYX
        obtain ⟨A'', hA''⟩ := hI.head
        refine ⟨hI.inv, hI.good, h1, h2, hI.pfx.trans hXY,
          fun x hch hxc => loopInv_mem_iff hx hI tau hch hxc, hI.filt, fun hspec => ?_⟩
        exact loopInvN_of_call hS hJp hx hI.inv hI.good hI.nodup hI.sub hI.disj hI.filt hI.base
          (hI.ord.trans (List.prefix_append _ _)) hn (Or.inr ⟨rfl, h1⟩)
          ⟨A'' ++ [e], by rw [hA'']; rfl⟩
          (by
            rw [List.mem_append, List.mem_singleton, not_or]
            exact ⟨fun h' => hI.np₀ (hI.sub _ h'), fun h' => h2 h'.symm⟩) hX hspec
    have hdom : CallDomN M P next J c X e := ⟨hc, hcX, hn, heX, hJc, (hS.nextEv_of_next hn).1⟩
    have hjh1 : 1 ≤ jh := by
      rcases Nat.eq_zero_or_pos jh with rfl | h'
      · exact absurd (Option.some.inj (hn.symm.trans tau.next)) hes
      · exact h'
    have hcpre := prefix_next_of_frozen hS hT hc hπ hjh1 hjh.le hfrz hn
    have hcpre' : c.order <+: (pt c πs jh).order := (List.prefix_append _ _).trans hcpre
    have heo : e ∉ c.order := fun h' => (hc.wf.not_mem_of_idx_eq_cnt
      (P.idx_of_nextEv ((hS.nextEv_of_next hn).1))) ((hc.mem e).mp h')
    have hiff : ∀ x ∈ c.order ++ [e],
        x ∈ insert r₀ (((pt c πs jh).add p₀ none none none).del r₀ p₀) ↔ x ∈ A ++ [e] := by
      intro x hx'
      rcases List.mem_append.mp hx' with hxc | hxe
      · have hxe : x ≠ e := fun h' => heo (h' ▸ hxc)
        rw [hmem x hcpre' hxc]
        simp [hxe]
      · rw [List.mem_singleton] at hxe
        subst hxe
        have hxH : x ∈ ((pt c πs jh).add p₀ none none none).G.events :=
          Finset.mem_insert_of_mem ((tau.inv.mem x).mp (hcpre.subset (by simp)))
        rw [mem_insert_del_iff hxH (Ne.symm hx.p₀_ne_r₀), tau.base]
        simp [heGp, hes]
    have hfilt : (c.order ++ [e]).filter (fun x => decide (x ∈ A ++ [e])) = A ++ [e] := by
      rw [List.filter_append]
      have : c.order.filter (fun x => decide (x ∈ A ++ [e])) =
          c.order.filter (fun x => decide (x ∈ A)) :=
        List.filter_congr fun x hx' => by
          have hxe : x ≠ e := fun h' => heo (h' ▸ hx')
          simp [hxe]
      rw [this, hfilt0]
      simp
    have hsubX : Sub X (pt c πs jh).G :=
      sub_of_tau hT hx tau hX (prefix_delList hx tau hcpre hiff hfilt)
    have ih₁' : ForcedCall M tie P next J c X S₁ := ih₁ e hdom
    obtain ⟨⟨πs', rfl⟩, hl₁⟩ := ih₁' πs d hπ jh hjh.le hsubX
    have hspec := getNext_specN hS hJp hD hT hb hdom h₁
    exact loop_continue hx hπ hspec.path hspec.pfx (hI₁ hspec) hl₁ hjh tau hsubX ih₂

/-! ### Existence along a supplied path

The search for a call is constructed along a supplied path that reaches a configuration containing
the target. The deferral targets of the loop are then closed restrictions of the graph at the
revisit on that path (`prefix_of_tau`), hence consistent, so no extension clause is used. -/

/-- The loop of Case 2 along a frozen path to the revisit at index `jh` (Must's `loop_exists`,
constructed on the path): it ends at the revisit, and its derivation is the path up to it. -/
theorem loop_path (hS : SchedSel M P pend next) (hJp : JPres M tie P next J)
    (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n) {c₀ : Config Q} {Gt : Graph Q} {r₀ p₀ : Ev Q}
    (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (IH : ∀ (c : Config Q) (X : Graph Q) (e : Ev Q), CallDomN M P next J c X e →
      c₀.G.events.card < c.G.events.card →
      ∀ (πc : List (Config Q)) (dc : Config Q), StepSeqN M tie next c πc dc →
      ∀ j ≤ πc.length, Sub X (pt c πc j).G →
      ∃ S c', GetNextN M tie P next (.call c X) S c' ∧ CallSpecN M tie P next c X e S c' ∧
        S <+: πc ∧ S.length ≤ j) :
    ∀ (k : ℕ) (c : Config Q) (A : List (Ev Q)) (X : Graph Q),
      P.threads.length * n - c.G.events.card = k → LoopInvN M tie P J c₀ Gt r₀ p₀ c A X →
      ∀ (πc : List (Config Q)) (dc : Config Q), StepSeqN M tie next c πc dc →
      ∀ jh < πc.length, TauFacts M tie P next c₀ Gt r₀ p₀ (pt c πc jh) (pt c πc (jh + 1)) →
      (∀ x ∈ c.G.events, (pt c πc jh).G.rf x = c.G.rf x ∧ (pt c πc jh).G.mrf x = c.G.mrf x) →
      ∃ S cL AL XL, GetNextN M tie P next (.loop (prefixExt c₀.G Gt p₀) p₀ c A) S cL ∧
        S = πc.take jh ∧ cL = pt c πc jh ∧ StepSeqN M tie next c S cL ∧
        (∀ d ∈ S, c.order <+: d.order ∧ c.G.IsPrefixOf d.G) ∧
        next cL.G = some p₀ ∧ LoopInvN M tie P J c₀ Gt r₀ p₀ cL AL XL := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro c A X hk hI πc dc hπ jh hjh tau hfrz
  obtain ⟨e, hn⟩ := hI.exists_next hS hT hx
  by_cases hes : e = p₀
  · subst hes
    obtain rfl := brk_forced hS hT hx hI hn hπ hjh tau hfrz
    exact ⟨[], c, A, X, .brk hn (hI.test_of hS hT hx hn (Or.inr rfl)), by simp, rfl, .nil c,
      fun _ h => absurd h List.not_mem_nil, hn, hI⟩
  have hc := hI.inv
  have hjh1 : 1 ≤ jh := by
    rcases Nat.eq_zero_or_pos jh with rfl | h'
    · exact absurd (Option.some.inj (hn.symm.trans tau.next)) hes
    · exact h'
  have hcpre := prefix_next_of_frozen hS hT hc hπ hjh1 hjh.le hfrz hn
  have hcpre' : c.order <+: (pt c πc jh).order := (List.prefix_append _ _).trans hcpre
  have hcard := hI.card_lt hx
  have keep : ∀ {X' : Graph Q} {S₁ : List (Config Q)} {c₁ : Config Q} {S₂ : List (Config Q)},
      CallSpecN M tie P next c X' e S₁ c₁ →
      (∀ d ∈ S₂, c₁.order <+: d.order ∧ c₁.G.IsPrefixOf d.G) →
      ∀ d ∈ S₁ ++ S₂, c.order <+: d.order ∧ c.G.IsPrefixOf d.G := by
    intro X' S₁ c₁ S₂ hs₁ hk₂ d hd
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨h1, h2⟩ := hs₁.keep d hd
      exact ⟨(List.prefix_append _ _).trans h1, h2⟩
    · obtain ⟨h1, h2⟩ := hk₂ d hd
      exact ⟨((List.prefix_append _ _).trans hs₁.ord).trans h1, hs₁.spfx.1.pre.trans h2⟩
  have hlt : ∀ {X' : Graph Q} {S₁ : List (Config Q)} {c₁ : Config Q},
      CallSpecN M tie P next c X' e S₁ c₁ → P.threads.length * n - c₁.G.events.card < k := by
    intro X' S₁ c₁ hs₁
    have hinv₁ := (hs₁.path.preserve (fun a b hs h => StepN.invE hS hs h) hI.inv).1
    have h1 := hs₁.spfx.card_lt
    have h2 := card_le_of_bounded hinv₁.wf hinv₁.exec hb
    omega
  by_cases ht : LoopTest M P (prefixExt c₀.G Gt p₀) p₀ c.G e
  · have heGp : e ∈ (prefixExt c₀.G Gt p₀).events := ht.2.resolve_right hes
    have hsubX : Sub X (pt c πc jh).G :=
      sub_of_tau hT hx tau hI.mc (prefix_delList hx tau hcpre'
        (fun x hxc => loopInv_mem_iff hx hI tau hcpre' hxc) hI.filt)
    have hdom : CallDomN M P next J c X e := ⟨hI.inv, hI.pfx, hn,
      (hI.gp_pfx hT hx).events_subset heGp, hI.good, (hS.nextEv_of_next hn).1⟩
    obtain ⟨S₁, c₁, h₁, hs₁, ⟨πs', rfl⟩, hl₁⟩ := IH c X e hdom hcard πc dc hπ jh hjh.le hsubX
    have hI₁ : LoopInvN M tie P J c₀ Gt r₀ p₀ c₁ A X :=
      loopInvN_of_call hS hJp hx hI.inv hI.good hI.nodup hI.sub hI.disj hI.filt hI.base
        (hI.ord.trans (List.prefix_append _ _)) hn (Or.inl ⟨rfl, heGp⟩) hI.head
        (fun h => hI.np₀ (hI.sub _ h)) hI.mc hs₁
    obtain ⟨jh', -, hjh', hπ', tau', hfrz', hpt, htake⟩ :=
      loop_shift hπ hs₁.path hs₁.pfx hl₁ hjh tau hsubX
    obtain ⟨S₂, cL, AL, XL, h₂, hS₂, hcL, hp₂, hk₂, hnL, hIL⟩ :=
      ih _ (hlt hs₁) c₁ A X rfl hI₁ πs' dc hπ' jh' hjh' tau' hfrz'
    exact ⟨S₁ ++ S₂, cL, AL, XL, .good hn hes ht hI.mc h₁ h₂, hS₂ ▸ htake.symm ▸ rfl,
      hcL.trans hpt.symm, hs₁.path.append hp₂, keep hs₁ hk₂, hnL, hIL⟩
  · obtain ⟨heGp, hes', heA, Y, hY, hYE, hXY, heY⟩ := hI.defer_factsS hS hT hx hn ht
    have heo : e ∉ c.order := fun h' =>
      (hc.wf.not_mem_of_idx_eq_cnt (hS.nextEv_of_next hn).2) ((hc.mem e).mp h')
    have hiff : ∀ x ∈ c.order ++ [e],
        x ∈ insert r₀ (((pt c πc jh).add p₀ none none none).del r₀ p₀) ↔ x ∈ A ++ [e] := by
      intro x hx'
      rcases List.mem_append.mp hx' with hxc | hxe
      · have hxe : x ≠ e := fun h' => heo (h' ▸ hxc)
        rw [loopInv_mem_iff hx hI tau hcpre' hxc]
        simp [hxe]
      · rw [List.mem_singleton] at hxe
        subst hxe
        have hxH : x ∈ ((pt c πc jh).add p₀ none none none).G.events :=
          Finset.mem_insert_of_mem ((tau.inv.mem x).mp (hcpre.subset (by simp)))
        rw [mem_insert_del_iff hxH (Ne.symm hx.p₀_ne_r₀), tau.base]
        simp [heGp, hes']
    have hfilt : (c.order ++ [e]).filter (fun x => decide (x ∈ A ++ [e])) = A ++ [e] := by
      rw [List.filter_append]
      have : c.order.filter (fun x => decide (x ∈ A ++ [e])) =
          c.order.filter (fun x => decide (x ∈ A)) :=
        List.filter_congr fun x hx' => by
          have hxe : x ≠ e := fun h' => heo (h' ▸ hx')
          simp [hxe]
      rw [this, hI.filt]
      simp
    have hYp := prefix_of_tau hT hx tau hY (prefix_delList hx tau hcpre hiff hfilt)
    have hXYp : Pfx M P X Y :=
      Pfx.of_isPrefixOf (ModelX.cons_of_isPrefixOf tau.inv.cons hYp) hYE hXY
    have hsubY : Sub Y (pt c πc jh).G := hYp.sub tau.inv.wf.supp
    have hdom : CallDomN M P next J c Y e :=
      ⟨hI.inv, hI.pfx.trans hXYp, hn, heY, hI.good, (hS.nextEv_of_next hn).1⟩
    obtain ⟨S₁, c₁, h₁, hs₁, ⟨πs', rfl⟩, hl₁⟩ := IH c Y e hdom hcard πc dc hπ jh hjh.le hsubY
    obtain ⟨A'', hA''⟩ := hI.head
    have hp₀A : p₀ ∉ A ++ [e] := by
      rw [List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h => hI.np₀ (hI.sub _ h), fun h => hes h.symm⟩
    have hI₁ : LoopInvN M tie P J c₀ Gt r₀ p₀ c₁ (A ++ [e]) Y :=
      loopInvN_of_call hS hJp hx hI.inv hI.good hI.nodup hI.sub hI.disj hI.filt hI.base
        (hI.ord.trans (List.prefix_append _ _)) hn (Or.inr ⟨rfl, heGp⟩)
        ⟨A'' ++ [e], by rw [hA'']; rfl⟩ hp₀A hY hs₁
    obtain ⟨jh', -, hjh', hπ', tau', hfrz', hpt, htake⟩ :=
      loop_shift hπ hs₁.path hs₁.pfx hl₁ hjh tau hsubY
    obtain ⟨S₂, cL, AL, XL, h₂, hS₂, hcL, hp₂, hk₂, hnL, hIL⟩ :=
      ih _ (hlt hs₁) c₁ _ Y rfl hI₁ πs' dc hπ' jh' hjh' tau' hfrz'
    exact ⟨S₁ ++ S₂, cL, AL, XL, .defer hn ht hY h₁ h₂, hS₂ ▸ htake.symm ▸ rfl,
      hcL.trans hpt.symm, hs₁.path.append hp₂, keep hs₁ hk₂, hnL, hIL⟩

/-- **A `GetNext` run along a supplied path**: if a path from `c` reaches a graph containing
`Gt`, a `GetNext` run for `(c, Gt)` exists, satisfies its specification and is a prefix of the
path. Unlike `getNext_existsN`, no `DeferCons` is assumed: the consistency of the deferral targets
comes from the path. -/
theorem getNext_forced_of_path (hS : SchedSel M P pend next) (hJp : JPres M tie P next J)
    (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n) {c : Config Q} {Gt : Graph Q} {e : Ev Q}
    (hd : CallDomN M P next J c Gt e) {πs : List (Config Q)} {d : Config Q}
    (hπ : StepSeqN M tie next c πs d) {j : ℕ} (hj : j ≤ πs.length)
    (hsub : Sub Gt (pt c πs j).G) :
    ∃ S c', GetNextN M tie P next (.call c Gt) S c' ∧ CallSpecN M tie P next c Gt e S c' ∧
      S <+: πs ∧ S.length ≤ j := by
  suffices H : ∀ (k m : ℕ) (c : Config Q) (Gt : Graph Q) (e : Ev Q),
      P.threads.length * n - c.G.events.card = k → Gt.Pr.card = m → CallDomN M P next J c Gt e →
      ∀ (πs : List (Config Q)) (d : Config Q), StepSeqN M tie next c πs d →
      ∀ j ≤ πs.length, Sub Gt (pt c πs j).G →
      ∃ S c', GetNextN M tie P next (.call c Gt) S c' ∧ CallSpecN M tie P next c Gt e S c' ∧
        S <+: πs ∧ S.length ≤ j from
    H _ _ c Gt e rfl rfl hd πs d hπ j hj hsub
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro c Gt e hk hm hd πs d hπ j hj hsub
  by_cases hc1 : (∀ s, Gt.rf e = some (.snd s) → s ∈ c.G.events) ∧
      ∀ w, Gt.mrf e = some (.w w) → w ∈ c.G.events
  · obtain ⟨S, c', h1, h2, rfl, hs, hpf⟩ := case1_existsX hS hd hc1.1 hc1.2
    obtain ⟨hpre, hj1⟩ := forced_case1 hS hT hd hs hpf hπ hj hsub
    exact ⟨[c'], c', h1, h2, hpre, by simpa using hj1⟩
  obtain ⟨p₀, hsrc, hnm⟩ : ∃ p₀, (Gt.rf e = some (.snd p₀) ∨ Gt.mrf e = some (.w p₀)) ∧
      p₀ ∉ c.G.events := by
    by_contra hne
    push_neg at hne
    exact hc1 ⟨fun s h => hne s (Or.inl h), fun w h => hne w (Or.inr h)⟩
  have hx : CtxN M P next J c Gt e p₀ := ⟨hd, hsrc, hnm⟩
  obtain ⟨i, hij, tau⟩ := case2_tau hS hT hx hπ hj hsub
  have hiπ : i < πs.length := by omega
  -- the first iteration defers `e`
  have hGpc := hx.gp_right
  have hr₀Gp := hx.r₀_not_mem
  have havGp : e ∈ M.availM P (prefixExt c.G Gt p₀) :=
    availM_stable hx.gp_left (hS.avail _ _ hd.next) hr₀Gp
  obtain ⟨X₁, hX₁, hcs⟩ :=
    maxCompletion_snocN (A := []) hT hGpc.wf maxCompletion_nil hGpc.cons havGp
  have hGpX₁ : Pfx M P (prefixExt c.G Gt p₀) X₁ := hx.first_defer hS hT hX₁
  have hX₁e : X₁.events = insert e (prefixExt c.G Gt p₀).events := by
    obtain ⟨-, src, msrc, out, -, rfl⟩ := hcs
    rfl
  have hr₀X₁ : e ∈ X₁.events := by rw [hX₁e]; exact Finset.mem_insert_self _ _
  have hlt : X₁.Pr.card < Gt.Pr.card :=
    producers_lt hd.pfx hx.cons_kind hx.p₀_mem hx.prod hx.nmem hX₁e
  have hsub₁ : Sub X₁ (pt c πs i).G :=
    sub_of_tau hT hx tau hX₁ ⟨((pt c πs i).add p₀ none none none).delList e p₀, rfl⟩
  obtain ⟨S₁, c₁, h₁, hs₁, ⟨πs', rfl⟩, hl₁⟩ :=
    ihm _ (hm ▸ hlt) c X₁ e hk rfl ⟨hd.inv, hx.gp_left.trans hGpX₁, hd.next, hr₀X₁, hd.good,
      hd.nev⟩ πs d hπ i hiπ.le hsub₁
  have hnt : ¬ LoopTest M P (prefixExt c.G Gt p₀) p₀ c.G e := by
    rintro ⟨-, h | h⟩
    · exact hr₀Gp h
    · exact hx.p₀_ne_r₀ h.symm
  have hI₁ : LoopInvN M tie P J c Gt e p₀ c₁ [e] X₁ := by
    refine loopInvN_of_call hS hJp (A := []) hx hd.inv hd.good List.nodup_nil (by simp) (by simp)
      (by simp) hd.inv.wf.isPrefixOf_refl (List.prefix_refl _) hd.next
      (Or.inr ⟨rfl, hr₀Gp⟩) ⟨[], rfl⟩ ?_ hX₁ hs₁
    simp only [List.nil_append, List.mem_singleton]
    exact hx.p₀_ne_r₀
  obtain ⟨jh', hijh, hjh', hπ', tau', hfrz', hpt, htake⟩ :=
    loop_shift hπ hs₁.path hs₁.pfx hl₁ hiπ tau hsub₁
  have IHo : ∀ (c' : Config Q) (X : Graph Q) (e' : Ev Q), CallDomN M P next J c' X e' →
      c.G.events.card < c'.G.events.card →
      ∀ (πc : List (Config Q)) (dc : Config Q), StepSeqN M tie next c' πc dc →
      ∀ j ≤ πc.length, Sub X (pt c' πc j).G →
      ∃ S c'', GetNextN M tie P next (.call c' X) S c'' ∧ CallSpecN M tie P next c' X e' S c'' ∧
        S <+: πc ∧ S.length ≤ j := by
    intro c' X e' hd' hlt' πc dc hπc j' hj' hsub'
    have h2 := card_le_of_bounded hd'.inv.wf hd'.inv.exec hb
    exact ihk (P.threads.length * n - c'.G.events.card) (by omega) _ c' X e' rfl rfl hd' πc dc
      hπc j' hj' hsub'
  obtain ⟨S₂, cL, AL, XL, h₂, hS₂, hcL, hp₂, hk₂, hnL, hIL⟩ :=
    loop_path hS hJp hT hb hx IHo _ c₁ [e] X₁ rfl hI₁ πs' d hπ' jh' hjh' tau' hfrz'
  have hloop : GetNextN M tie P next (.loop (prefixExt c.G Gt p₀) p₀ c []) (S₁ ++ S₂) cL :=
    .defer hd.next hnt hX₁ h₁ h₂
  have hpath : StepSeqN M tie next c (S₁ ++ S₂) cL := hs₁.path.append hp₂
  have hkeep : ∀ d ∈ S₁ ++ S₂, c.order ++ [e] <+: d.order ∧ c.G.IsPrefixOf d.G := by
    intro d hd'
    rcases List.mem_append.mp hd' with h | h
    · exact hs₁.keep d h
    · obtain ⟨h1, h2⟩ := hk₂ d h
      exact ⟨hs₁.ord.trans h1, hs₁.spfx.1.pre.trans h2⟩
  obtain ⟨S', c', hg, hspec, rfl, hshape⟩ := case2_specN hS hT hx hloop hpath hkeep hnL hIL
  have hSi : S₁ ++ S₂ = (S₁ ++ πs').take i := by rw [hS₂]; exact htake
  have hlen : S₂.length = jh' := by rw [hS₂, List.length_take]; omega
  subst hcL
  rw [← hpt] at hshape
  refine ⟨_, c', hg, hspec, ?_, by simp [hlen]; omega⟩
  rw [hSi]
  rcases hshape with ⟨hR, rfl⟩ | ⟨x, wp, hRd, hW, rfl, hpa⟩
  · rw [← tau.stepS hR, take_succ_pt hiπ]
    exact List.take_prefix _ _
  · obtain ⟨x', wp', hW', hbeq, hpa'⟩ := tau.stepW hRd
    have hxx : x' = x := hW'.loc_eq hW
    subst hxx
    have hwp : wp = wp' := PosAgree.unique (keptG_not_mem_co x') hpa hpa'
    subst hwp
    rw [← hbeq, take_succ_pt hiπ]
    exact List.take_prefix _ _

/-! ### Optimality -/

/-- The next event of a configuration with a step. -/
theorem StepN.exists_next {a b : Config Q} (h : StepN M tie next a b) :
    ∃ e, next a.G = some e := by
  cases h with
  | nr h => exact ⟨_, h.1⟩
  | nrW hn _ _ _ => exact ⟨_, hn⟩
  | revS hn _ _ _ => exact ⟨_, hn⟩
  | revW hn _ _ _ _ => exact ⟨_, hn⟩

/-- A nonempty sequence of algorithmic steps never returns to the graph it started from. -/
theorem StepSeqN.eq_nil_of_graph_eq (hS : SchedSel M P pend next) (hT : TieQ9E M tie)
    {c d : Config Q} {πs : List (Config Q)}
    (hc : c.InvE M P) (h : StepSeqN M tie next c πs d) (hG : d.G = c.G) : πs = [] := by
  by_contra hne
  have hlen : 1 ≤ πs.length := List.length_pos_iff.mpr hne
  have hd : pt c πs πs.length = d := h.pt_last
  obtain ⟨e, hn⟩ := (h.step' (i := 0) (by omega)).exists_next
  have hpre := prefix_next_of_frozen hS hT hc h hlen le_rfl
    (fun x _ => by rw [hd, hG]; exact ⟨rfl, rfl⟩) hn
  rw [hd] at hpre
  have hed : e ∈ d.G.events := ((StepSeqN.invE hS h hc).1.mem e).mp (hpre.subset (by simp))
  rw [hG] at hed
  exact hc.wf.not_mem_of_idx_eq_cnt (P.idx_of_nextEv ((hS.nextEv_of_next hn).1)) hed

/-- **Uniqueness of paths to a graph** (Must's `stepSeq_unique_of_pfx`). -/
theorem stepSeq_unique_of_pfx (hS : SchedSel M P pend next) (hJp : JPres M tie P next J)
    (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n) {G : Graph Q} :
    ∀ (k : ℕ) (c : Config Q), P.threads.length * n - c.G.events.card = k → c.InvE M P → J c →
      Pfx M P c.G G → ∀ {πs₁ πs₂ : List (Config Q)} {d₁ d₂ : Config Q},
      StepSeqN M tie next c πs₁ d₁ → StepSeqN M tie next c πs₂ d₂ → d₁.G = G → d₂.G = G → πs₁ = πs₂ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro c hk hc hJc hp πs₁ πs₂ d₁ d₂ h₁ h₂ hG₁ hG₂
  by_cases heq : c.G = G
  · rw [h₁.eq_nil_of_graph_eq hS hT hc (hG₁.trans heq.symm),
      h₂.eq_nil_of_graph_eq hS hT hc (hG₂.trans heq.symm)]
  have hne₁ : πs₁ ≠ [] := by
    rintro rfl
    cases h₁
    exact heq hG₁
  have hlen₁ : 1 ≤ πs₁.length := List.length_pos_iff.mpr hne₁
  obtain ⟨e, hn⟩ := (h₁.step' (i := 0) (by omega)).exists_next
  have hd₁ : pt c πs₁ πs₁.length = d₁ := h₁.pt_last
  have hd₂ : pt c πs₂ πs₂.length = d₂ := h₂.pt_last
  have hfin₁ : ∀ x ∈ c.G.events, (pt c πs₁ πs₁.length).G.rf x = c.G.rf x ∧
      (pt c πs₁ πs₁.length).G.mrf x = c.G.mrf x := fun x hx' => by
    rw [hd₁, hG₁]
    exact ⟨(hp.rf_eq hx').symm, (hp.mrf_eq hx').symm⟩
  have hpre := prefix_next_of_frozen hS hT hc h₁ hlen₁ le_rfl hfin₁ hn
  rw [hd₁] at hpre
  have heG : e ∈ G.events := by
    rw [← hG₁]
    exact ((StepSeqN.invE hS h₁ hc).1.mem e).mp (hpre.subset (by simp))
  have hdom : CallDomN M P next J c G e := ⟨hc, hp, hn, heG, hJc, (hS.nextEv_of_next hn).1⟩
  have hsub₁ : Sub G (pt c πs₁ πs₁.length).G := by
    rw [hd₁, hG₁]
    exact Sub.refl G hp.wf'.supp
  have hsub₂ : Sub G (pt c πs₂ πs₂.length).G := by
    rw [hd₂, hG₂]
    exact Sub.refl G hp.wf'.supp
  obtain ⟨S, c', hgn, hspec, ⟨ρ₁, rfl⟩, -⟩ := getNext_forced_of_path hS hJp hT hb hdom h₁ le_rfl hsub₁
  obtain ⟨S', c'', hgn', -, ⟨ρ₂, rfl⟩, -⟩ := getNext_forced_of_path hS hJp hT hb hdom h₂ le_rfl hsub₂
  obtain ⟨rfl, rfl⟩ := hgn.det hgn'
  have hc'₁ : pt c (S ++ ρ₁) S.length = c' := by
    rw [pt_eq (by simp)]
    exact StepSeqN.getElem_of_prefix hspec.path (List.prefix_append _ _)
  have hc'₂ : pt c (S ++ ρ₂) S.length = c' := by
    rw [pt_eq (by simp)]
    exact StepSeqN.getElem_of_prefix hspec.path (List.prefix_append _ _)
  have hρ₁ : StepSeqN M tie next c' ρ₁ d₁ := by
    have := h₁.drop (i := S.length) (by simp)
    rw [← pt_eq (by simp), hc'₁] at this
    simpa using this
  have hρ₂ : StepSeqN M tie next c' ρ₂ d₂ := by
    have := h₂.drop (i := S.length) (by simp)
    rw [← pt_eq (by simp), hc'₂] at this
    simpa using this
  obtain ⟨⟨hc', hJc'⟩, -⟩ := StepSeqN.preserve (I := fun d => d.InvE M P ∧ J d)
    (fun a b hs h => ⟨StepN.invE hS hs h.1, hJp a b h.1 h.2 hs⟩) hspec.path ⟨hc, hJc⟩
  have hlt : P.threads.length * n - c'.G.events.card < k := by
    have h1 := hspec.spfx.card_lt
    have h2 := card_le_of_bounded hc'.wf hc'.exec hb
    omega
  rw [ih _ hlt c' rfl hc' hJc' hspec.pfx hρ₁ hρ₂ hG₁ hG₂]

/-- **Optimality** for a scheduler: two sequences of algorithmic steps from the initial
configuration that end in configurations with the same graph are equal, and so are their ends. -/
theorem optimalityN (hS : SchedSel M P pend next) (hJp : JPres M tie P next J)
    (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n)
    (hJi : J Config.init) {S₁ S₂ : List (Config Q)} {c₁ c₂ : Config Q}
    (h₁ : StepSeqN M tie next Config.init S₁ c₁) (h₂ : StepSeqN M tie next Config.init S₂ c₂)
    (hG : c₁.G = c₂.G) : S₁ = S₂ ∧ c₁ = c₂ := by
  have hi : (Config.init : Config Q).InvE M P := Config.inv_init
  have hc₁ := (StepSeqN.invE hS h₁ hi).1
  have hp : Pfx M P (Config.init : Config Q).G c₁.G :=
    Pfx.of_isPrefixOf hc₁.cons hc₁.exec (Graph.empty_isPrefixOf _)
  have hS' := stepSeq_unique_of_pfx hS hJp hT hb _ Config.init rfl hi hJi hp h₁ h₂ rfl hG.symm
  subst hS'
  exact ⟨rfl, h₁.pt_last.symm.trans h₂.pt_last⟩

section Model

variable {M : Model Q} {P : Program Q} {tie : Tie Q}

/-- **`optimalityX`** (Must's `optimality`, Theorem 4.1 (a)): two sequences of algorithmic steps
from the initial configuration that end in configurations with the same graph are equal, and so
are their ends. Moved here from `Total.lean`, statement unchanged. -/
theorem optimalityX (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n) {S₁ S₂ : List (Config Q)}
    {c₁ c₂ : Config Q} (h₁ : StepSeq M tie P Config.init S₁ c₁)
    (h₂ : StepSeq M tie P Config.init S₂ c₂) (hG : c₁.G = c₂.G) : S₁ = S₂ ∧ c₁ = c₂ :=
  optimalityN (schedSel_nextP M.toModelX P) Model.jPres hT hb trivial h₁ h₂ hG

/-- `ReachX.eq_of_abs_eq` (Must's `ReachM.eq_of_abs_eq`): reachable configurations with the same
graph are equal. Moved here from `Total.lean`, statement unchanged. -/
theorem ReachX.eq_of_abs_eq (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n) {c₁ c₂ : Config Q}
    (h₁ : ReachX M tie P c₁) (h₂ : ReachX M tie P c₂) (hG : c₁.G = c₂.G) : c₁ = c₂ := by
  obtain ⟨S₁, hS₁⟩ := h₁.exists_stepSeq
  obtain ⟨S₂, hS₂⟩ := h₂.exists_stepSeq
  exact (optimalityX hT hb hS₁ hS₂ hG).2

/-- Every reachable configuration is reached along exactly one sequence of steps. -/
theorem stepSeq_uniqueX (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n) {S₁ S₂ : List (Config Q)}
    {c : Config Q} (h₁ : StepSeq M tie P Config.init S₁ c)
    (h₂ : StepSeq M tie P Config.init S₂ c) : S₁ = S₂ :=
  (optimalityX hT hb h₁ h₂ rfl).1

/-- Must's `production_unique` (Theorem A.19). -/
theorem production_uniqueX (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n) {Gf : Graph Q}
    (hG : M.Sem P Gf) :
    ∃ S c, ProdSeq M tie P Gf Config.init S c ∧ StepSeq M tie P Config.init S c ∧ c.G = Gf ∧
      ∀ S' c', StepSeq M tie P Config.init S' c' → c'.G = Gf → S' = S ∧ c' = c := by
  obtain ⟨S, c, h1, h2, h3, -⟩ := productionSequence_reachesX hT hb hG
  exact ⟨S, c, h1, h2, h3, fun S' c' h' hG' => optimalityX hT hb h' h2 (hG'.trans h3.symm)⟩

/-- Predecessors are unique (Must's `StepM.pred_unique`). -/
theorem StepX.pred_unique (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n) {a₁ a₂ b : Config Q}
    (h₁ : ReachX M tie P a₁) (h₂ : ReachX M tie P a₂) (s₁ : StepX M tie P a₁ b)
    (s₂ : StepX M tie P a₂ b) : a₁ = a₂ := by
  obtain ⟨S₁, hS₁⟩ := h₁.exists_stepSeq
  obtain ⟨S₂, hS₂⟩ := h₂.exists_stepSeq
  have h := (optimalityX hT hb (hS₁.append (.single s₁)) (hS₂.append (.single s₂)) rfl).1
  have hl : S₁.length = S₂.length := by
    have := congrArg List.length h
    simpa using this
  have e₁ := hS₁.pt_last
  have e₂ := hS₂.pt_last
  have k₁ : pt Config.init (S₁ ++ [b]) S₁.length = a₁ := by
    rw [pt_eq (by simp), ← e₁, pt_eq le_rfl]
    have e : (Config.init :: (S₁ ++ [b]))[S₁.length]'(by simp; omega) =
        ((Config.init :: S₁) ++ [b])[S₁.length]'(by simp; omega) := rfl
    rw [e, List.getElem_append_left (by simp)]
  have k₂ : pt Config.init (S₂ ++ [b]) S₂.length = a₂ := by
    rw [pt_eq (by simp), ← e₂, pt_eq le_rfl]
    have e : (Config.init :: (S₂ ++ [b]))[S₂.length]'(by simp; omega) =
        ((Config.init :: S₂) ++ [b])[S₂.length]'(by simp; omega) := rfl
    rw [e, List.getElem_append_left (by simp)]
  rw [← k₁, ← k₂, h, hl]

end Model

end Mixed.Pf

#print axioms Mixed.Pf.forced_case1
#print axioms Mixed.Pf.tau_main
#print axioms Mixed.Pf.case2_tau
#print axioms Mixed.Pf.getNext_forced
#print axioms Mixed.Pf.stepSeq_unique_of_pfx
#print axioms Mixed.Pf.optimalityX
#print axioms Mixed.Pf.ReachX.eq_of_abs_eq
#print axioms Mixed.Pf.production_uniqueX
#print axioms Mixed.Pf.StepX.pred_unique
