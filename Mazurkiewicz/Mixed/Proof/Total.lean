import Mazurkiewicz.Mixed.Proof.Break

/-!
# Mixed: totality of `GetNext`, completeness

Mirrors `Must/CompleteM.lean` (`getNext_exists`, `prodSeq_exists`, `productionSequence_reaches`,
`completeM`, `reported_iff_sem`). Moved here from `Complete.lean` (statements unchanged), since
Case 2 of `getNext_existsX` uses `Loop.lean` and `Break.lean`. `optimalityX` and
`ReachX.eq_of_abs_eq` moved on to `Forcing.lean` (statements unchanged), where they are proved.

`getNext_existsX` is proved by induction on `⟨N − |G_s.E|, |G_t.Pr|⟩` (`producers_lt`): Case 1 by
`case1_existsX`; Case 2 by the first deferral of `r₀` (the call on `X₁ = G_p + r₀`, smaller
producer count), `loop_exists` (calls on larger graphs), the break facts, `revGuard` and the
revisit graph equations (`revisit_graphS`, `revisit_graphW`, `exists_posAgree`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : ModelX Q} {P : Program Q} {tie : Tie Q} {next : Graph Q → Option (Ev Q)}
  {pend : Graph Q → Ev Q → Prop} {J : Config Q → Prop}

/-- The end of Case 2 (Must's `case2_exists` after the loop): from the end `cL` of the loop,
where `next` is `p₀` and the loop invariant holds, the revisit of `r₀` by `p₀` gives the result of
the call and its specification. -/
theorem case2_specN (hS : SchedSel M P pend next) (hT : TieQ9E M tie) {c₀ : Config Q}
    {Gt : Graph Q} {r₀ p₀ : Ev Q} (hx : CtxN M P next J c₀ Gt r₀ p₀) {S : List (Config Q)}
    {cL : Config Q} {AL : List (Ev Q)} {XL : Graph Q}
    (hloop : GetNextN M tie P next (.loop (prefixExt c₀.G Gt p₀) p₀ c₀ []) S cL)
    (hpath : StepSeqN M tie next c₀ S cL)
    (hkeep : ∀ d ∈ S, c₀.order ++ [r₀] <+: d.order ∧ c₀.G.IsPrefixOf d.G)
    (hnL : next cL.G = some p₀) (hIL : LoopInvN M tie P J c₀ Gt r₀ p₀ cL AL XL) :
    ∃ S' c', GetNextN M tie P next (.call c₀ Gt) S' c' ∧ CallSpecN M tie P next c₀ Gt r₀ S' c' ∧
      S' = S ++ [c'] ∧
      ((r₀.IsRecv ∧ c' = (cL.add p₀ none none none).revisitCfgS r₀ p₀) ∨
        ∃ x wp, r₀.IsRead ∧ p₀.IsWriteOf x ∧ c' = (cL.add p₀ none none none).revisitCfgW r₀ p₀ wp ∧
          PosAgree ((keptG (cL.add p₀ none none none) r₀ p₀).co x) p₀ wp
            ((Gt.co x).filter (fun z => decide (z ∈ insert p₀
              (keptG (cL.add p₀ none none none) r₀ p₀).events)))) := by
  have hd := hx.dom
  have hnot := hx.not_test
  have hsp := hx.revTarget_sPfx
  have hr₀n : r₀ ∈ (revTarget c₀.G Gt p₀ r₀).events := hx.mem_revTarget.mpr (Or.inl rfl)
  -- the revisit of line 23
  rcases hx.kind with ⟨hrf, hR, -, -⟩ | ⟨hmrf, y, -, hy⟩
  · refine ⟨S ++ [(cL.add p₀ none none none).revisitCfgS r₀ p₀], _,
      .case2S hd.next hnot hR hrf hloop, ?_, rfl, Or.inl ⟨hR, rfl⟩⟩
    have hG := hIL.revisit_graphS hS hT hx hnL hrf
    have hord := hIL.revisit_order hS hT hx hnL
    refine ⟨hpath.append (.single (hIL.stepX_revisitS hS hT hx hnL hrf)), hG ▸ hx.revTarget_pfx,
      hG ▸ hsp, hG ▸ hr₀n, hord, fun d hd' => ?_⟩
    rcases List.mem_append.mp hd' with h | h
    · exact hkeep d h
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨hord, hG ▸ hsp.1.pre⟩
  · have hRd : r₀.IsRead := ((hx.gt_wf.mrf_mem _ _ hmrf).2.choose_spec.1).isRead
    obtain ⟨wp, hpa⟩ := hIL.exists_posAgree hS hT hx hnL hRd hy
    refine ⟨S ++ [(cL.add p₀ none none none).revisitCfgW r₀ p₀ wp], _,
      .case2W hd.next hnot hRd hmrf hy hloop hpa, ?_, rfl, Or.inr ⟨_, wp, hRd, hy, rfl, hpa⟩⟩
    have hG := hIL.revisit_graphW hS hT hx hnL hmrf hy hpa
    have hord := hIL.revisit_orderW hS hT hx hnL wp
    refine ⟨hpath.append (.single (hIL.stepX_revisitW hS hT hx hnL hmrf hy hpa)),
      hG ▸ hx.revTarget_pfx, hG ▸ hsp, hG ▸ hr₀n, hord, fun d hd' => ?_⟩
    rcases List.mem_append.mp hd' with h | h
    · exact hkeep d h
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨hord, hG ▸ hsp.1.pre⟩

/-- The first deferral of a revisit, of `r₀` itself, gives a consistent target: `r₀` is not a
write. -/
theorem CtxN.first_defer (hS : SchedSel M P pend next) (hT : TieQ9E M tie) {c₀ : Config Q}
    {Gt : Graph Q} {r₀ p₀ : Ev Q} (hx : CtxN M P next J c₀ Gt r₀ p₀) {X₁ : Graph Q}
    (hX₁ : maxCompletion tie P (prefixExt c₀.G Gt p₀) ([] ++ [r₀]) = some X₁) :
    Pfx M P (prefixExt c₀.G Gt p₀) X₁ := by
  have hGpc := hx.gp_right
  have havGp : r₀ ∈ M.availM P (prefixExt c₀.G Gt p₀) :=
    availM_stable hx.gp_left (hS.avail _ _ hx.dom.next) hx.r₀_not_mem
  obtain ⟨X₁', hX₁', hcs⟩ :=
    maxCompletion_snocN (A := []) hT hGpc.wf maxCompletion_nil hGpc.cons havGp
  obtain rfl : X₁ = X₁' := Option.some.inj (hX₁.symm.trans hX₁')
  obtain ⟨hw, hE, hpre⟩ := hcs.pre hT hGpc.wf hGpc.exec
  refine Pfx.of_isPrefixOf ?_ hE hpre
  obtain ⟨hn₁, src, msrc, out, hc, rfl⟩ := hcs
  exact hc.consN hT hGpc.cons (P.idx_of_nextEv hn₁)
    (fun hW => absurd hW (fun h => hx.cons_kind.elim (fun h' => h.not_isRecv h')
      (fun h' => h'.not_isWrite h)))

/-- Case 2 of `GetNext`, given `GetNext` on every call with a smaller measure. -/
theorem case2_existsN (hS : SchedSel M P pend next) (hJ : JPres M tie P next J)
    (hD : DeferCons M tie P next J) (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n) {c₀ : Config Q}
    {Gt : Graph Q} {r₀ p₀ : Ev Q} (hx : CtxN M P next J c₀ Gt r₀ p₀)
    (IHo : ∀ (c : Config Q) (X : Graph Q) (e : Ev Q), CallDomN M P next J c X e →
      c₀.G.events.card < c.G.events.card →
      ∃ S c', GetNextN M tie P next (.call c X) S c' ∧ CallSpecN M tie P next c X e S c')
    (IHi : ∀ (X : Graph Q), CallDomN M P next J c₀ X r₀ → X.Pr.card < Gt.Pr.card →
      ∃ S c', GetNextN M tie P next (.call c₀ X) S c' ∧ CallSpecN M tie P next c₀ X r₀ S c') :
    ∃ S c', GetNextN M tie P next (.call c₀ Gt) S c' ∧ CallSpecN M tie P next c₀ Gt r₀ S c' := by
  have hd := hx.dom
  have hGpc := hx.gp_right
  -- the first iteration defers `r₀`
  have hr₀Gp := hx.r₀_not_mem
  have havGp : r₀ ∈ M.availM P (prefixExt c₀.G Gt p₀) :=
    availM_stable hx.gp_left (hS.avail _ _ hd.next) hr₀Gp
  obtain ⟨X₁, hX₁, hcs⟩ :=
    maxCompletion_snocN (A := []) hT hGpc.wf maxCompletion_nil hGpc.cons havGp
  have hGpX₁ : Pfx M P (prefixExt c₀.G Gt p₀) X₁ := hx.first_defer hS hT hX₁
  have hX₁e : X₁.events = insert r₀ (prefixExt c₀.G Gt p₀).events := by
    obtain ⟨-, src, msrc, out, -, rfl⟩ := hcs
    rfl
  have hr₀X₁ : r₀ ∈ X₁.events := by rw [hX₁e]; exact Finset.mem_insert_self _ _
  have hlt : X₁.Pr.card < Gt.Pr.card :=
    producers_lt hd.pfx hx.cons_kind hx.p₀_mem hx.prod hx.nmem hX₁e
  obtain ⟨S₁, c₁, h₁, hs₁⟩ :=
    IHi X₁ ⟨hd.inv, hx.gp_left.trans hGpX₁, hd.next, hr₀X₁, hd.good, hd.nev⟩ hlt
  have hnt : ¬ LoopTest M P (prefixExt c₀.G Gt p₀) p₀ c₀.G r₀ := by
    rintro ⟨-, h | h⟩
    · exact hr₀Gp h
    · exact hx.p₀_ne_r₀ h.symm
  have hr₀c₀ := hx.r₀_not_mem_c₀
  have hI₁ : LoopInvN M tie P J c₀ Gt r₀ p₀ c₁ [r₀] X₁ := by
    refine loopInvN_of_call hS hJ (A := []) hx hd.inv hd.good List.nodup_nil (by simp) (by simp)
      (by simp) hd.inv.wf.isPrefixOf_refl (List.prefix_refl _) hd.next
      (Or.inr ⟨rfl, hr₀Gp⟩) ⟨[], rfl⟩ ?_ hX₁ hs₁
    simp only [List.nil_append, List.mem_singleton]
    exact hx.p₀_ne_r₀
  have hlt₁ := hI₁.card_lt hx
  obtain ⟨S₂, cL, AL, XL, h₂, hp₂, hk₂, hnL, hIL⟩ :=
    loop_existsN hS hJ hD hT hb hx IHo _ c₁ [r₀] X₁ rfl hI₁
  have hloop : GetNextN M tie P next (.loop (prefixExt c₀.G Gt p₀) p₀ c₀ []) (S₁ ++ S₂) cL :=
    .defer hd.next hnt hX₁ h₁ h₂
  have hnot := hx.not_test
  have hpath : StepSeqN M tie next c₀ (S₁ ++ S₂) cL := hs₁.path.append hp₂
  have hkeep : ∀ d ∈ S₁ ++ S₂, c₀.order ++ [r₀] <+: d.order ∧ c₀.G.IsPrefixOf d.G := by
    intro d hd'
    rcases List.mem_append.mp hd' with h | h
    · exact hs₁.keep d h
    · obtain ⟨h1, h2⟩ := hk₂ d h
      exact ⟨hs₁.ord.trans h1, hs₁.spfx.1.pre.trans h2⟩
  obtain ⟨S', c', h1, h2, -⟩ := case2_specN hS hT hx hloop hpath hkeep hnL hIL
  exact ⟨S', c', h1, h2⟩

/-- **`getNext_existsX`** (Must's `getNext_exists`, Lemma A.16 ⟨1⟩1): on its domain `GetNext`
has a result, and it meets `CallSpec`. -/
theorem getNext_existsN (hS : SchedSel M P pend next) (hJ : JPres M tie P next J)
    (hD : DeferCons M tie P next J) (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n) {c : Config Q}
    {Gt : Graph Q} {e : Ev Q} (hd : CallDomN M P next J c Gt e) :
    ∃ S c', GetNextN M tie P next (.call c Gt) S c' ∧ CallSpecN M tie P next c Gt e S c' := by
  suffices H : ∀ (k m : ℕ) (c : Config Q) (Gt : Graph Q) (e : Ev Q),
      P.threads.length * n - c.G.events.card = k → Gt.Pr.card = m → CallDomN M P next J c Gt e →
      ∃ S c', GetNextN M tie P next (.call c Gt) S c' ∧ CallSpecN M tie P next c Gt e S c' from
    H _ _ c Gt e rfl rfl hd
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro c Gt e hk hm hd
  by_cases hc1 : (∀ s, Gt.rf e = some (.snd s) → s ∈ c.G.events) ∧
      ∀ w, Gt.mrf e = some (.w w) → w ∈ c.G.events
  · obtain ⟨S, c', h1, h2, -⟩ := case1_existsX hS hd hc1.1 hc1.2
    exact ⟨S, c', h1, h2⟩
  · obtain ⟨p₀, hsrc, hnm⟩ : ∃ p₀, (Gt.rf e = some (.snd p₀) ∨ Gt.mrf e = some (.w p₀)) ∧
        p₀ ∉ c.G.events := by
      by_contra hne
      push_neg at hne
      exact hc1 ⟨fun s h => hne s (Or.inl h), fun w h => hne w (Or.inr h)⟩
    have hx : CtxN M P next J c Gt e p₀ := ⟨hd, hsrc, hnm⟩
    refine case2_existsN hS hJ hD hT hb hx (fun c' X e' hd' hlt => ?_) (fun X hd' hlt => ?_)
    · have h2 := card_le_of_bounded hd'.inv.wf hd'.inv.exec hb
      exact ihk (P.threads.length * n - c'.G.events.card) (by omega) _ c' X e' rfl rfl hd'
    · exact ihm _ (hm ▸ hlt) c X e hk rfl hd'

/-- `getNext_specX` (Must's `getNext_spec`): every result of `GetNext` on its domain meets
`CallSpec` (from `getNext_existsX` and `GetNext.det`). -/
theorem getNext_specN (hS : SchedSel M P pend next) (hJ : JPres M tie P next J)
    (hD : DeferCons M tie P next J) (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n) {c : Config Q}
    {Gt : Graph Q} {e : Ev Q} {S : List (Config Q)} {c' : Config Q} (hd : CallDomN M P next J c Gt e)
    (h : GetNextN M tie P next (.call c Gt) S c') : CallSpecN M tie P next c Gt e S c' := by
  obtain ⟨S', c'', h', hs⟩ := getNext_existsN hS hJ hD hT hb hd
  obtain ⟨rfl, rfl⟩ := h.det h'
  exact hs


/-- The outer loop of `ProductionSequence` (Must's `prodSeq_exists`). -/
theorem prodSeq_existsN (hS : SchedSel M P pend next) (hJ : JPres M tie P next J)
    (hD : DeferCons M tie P next J) (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n) {Gf : Graph Q}
    (hf : M.FullM P Gf) :
    ∀ (k : ℕ) (c : Config Q), P.threads.length * n - c.G.events.card = k → c.InvE M P → J c →
      Pfx M P c.G Gf →
      ∃ S c', ProdSeqN M tie P next Gf c S c' ∧ StepSeqN M tie next c S c' ∧ c'.G = Gf := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro c hk hc hJc hp
  by_cases heq : c.G = Gf
  · exact ⟨[], c, .done heq, .nil c, heq⟩
  have hsp : SPfx M P c.G Gf := ⟨hp, heq⟩
  obtain ⟨y, -, -, hy⟩ := exists_avail_of_sPfx hsp
  obtain ⟨e, hn⟩ := hS.isSome_of_mem hy
  have he : e ∈ Gf.events := hS.next_mem_of_full hp hf hn
  obtain ⟨S₁, c₁, h₁, hs₁⟩ :=
    getNext_existsN hS hJ hD hT hb ⟨hc, hp, hn, he, hJc, (hS.nextEv_of_next hn).1⟩
  have hIJ := (hs₁.path.preserve (I := fun d => d.InvE M P ∧ J d)
    (fun a b hs h => ⟨hs.invE hS h.1, hJ a b h.1 h.2 hs⟩) ⟨hc, hJc⟩).1
  have hc₁ := hIJ.1
  have hlt : P.threads.length * n - c₁.G.events.card < k := by
    have h1 := hs₁.spfx.card_lt
    have h2 := card_le_of_bounded hc₁.wf hc₁.exec hb
    omega
  obtain ⟨S₂, c₂, h₂, hp₂, heq₂⟩ := ih _ hlt c₁ rfl hc₁ hIJ.2 hs₁.pfx
  exact ⟨S₁ ++ S₂, c₂, .step heq h₁ h₂, hs₁.path.append hp₂, heq₂⟩

/-! ### The instance for a model: the scheduler `nextP` -/

section Model

variable {M : Model Q} {P : Program Q} {tie : Tie Q}

/-- **`getNext_existsX`** (Must's `getNext_exists`, Lemma A.16 ⟨1⟩1): on its domain `GetNext`
has a result, and it meets `CallSpec`. -/
theorem getNext_existsX (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n) {c : Config Q}
    {Gt : Graph Q} {e : Ev Q} (hd : CallDom M P c Gt e) :
    ∃ S c', GetNext M tie P (.call c Gt) S c' ∧ CallSpec M tie P c Gt e S c' :=
  getNext_existsN (Model.schedSel M P) Model.jPres (Model.deferCons hT) hT hb hd

/-- `getNext_specX` (Must's `getNext_spec`). -/
theorem getNext_specX (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n) {c : Config Q}
    {Gt : Graph Q} {e : Ev Q} {S : List (Config Q)} {c' : Config Q} (hd : CallDom M P c Gt e)
    (h : GetNext M tie P (.call c Gt) S c') : CallSpec M tie P c Gt e S c' :=
  getNext_specN (Model.schedSel M P) Model.jPres (Model.deferCons hT) hT hb hd h

/-- The outer loop of `ProductionSequence` (Must's `prodSeq_exists`). -/
theorem prodSeq_existsX (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n) {Gf : Graph Q}
    (hf : M.FullM P Gf) :
    ∀ (k : ℕ) (c : Config Q), P.threads.length * n - c.G.events.card = k → c.Inv M P →
      Pfx M P c.G Gf →
      ∃ S c', ProdSeq M tie P Gf c S c' ∧ StepSeq M tie P c S c' ∧ c'.G = Gf :=
  fun k c hk hc hp =>
    prodSeq_existsN (Model.schedSel M P) Model.jPres (Model.deferCons hT) hT hb hf k c hk hc
      trivial hp

/-- `productionSequence_reachesX` (Must's, Lemma A.16). -/
theorem productionSequence_reachesX (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n)
    {Gf : Graph Q} (hG : M.Sem P Gf) :
    ∃ S c', ProdSeq M tie P Gf Config.init S c' ∧ StepSeq M tie P Config.init S c' ∧
      c'.G = Gf ∧ ReachX M tie P c' := by
  obtain ⟨-, hE, hc, hf⟩ := hG
  obtain ⟨S, c', h1, h2, h3⟩ := prodSeq_existsX hT hb hf _ Config.init rfl Config.inv_init
    (Pfx.of_isPrefixOf hc hE (Graph.empty_isPrefixOf Gf))
  exact ⟨S, c', h1, h2, h3, h2.reachX .refl⟩

/-- **`completeX`** (Must's `completeM`, Theorem 4.1 completeness): for a bounded program, every
`G ∈ ⟦P⟧` is the graph of a reachable configuration without next event. -/
theorem completeX (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n) {G : Graph Q}
    (hG : M.Sem P G) : ∃ c, ReachX M tie P c ∧ c.G = G ∧ M.nextP P c.G = none := by
  obtain ⟨S, c, -, -, h3, h4⟩ := productionSequence_reachesX hT hb hG
  refine ⟨c, h4, h3, ?_⟩
  rw [h3]
  exact Model.nextP_eq_none_iff.mpr hG.2.2.2

/-- Soundness (`reported_mem_semX`, proved) and completeness (`completeX`) together (Must's
`reported_iff_sem`). -/
theorem reported_iff_semX (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n) {G : Graph Q} :
    (∃ c, ReachX M tie P c ∧ M.nextP P c.G = none ∧ c.G = G) ↔ M.Sem P G := by
  constructor
  · rintro ⟨c, h1, h2, rfl⟩
    exact reported_mem_semX h1 h2
  · intro h
    obtain ⟨c, h1, h2, h3⟩ := completeX hT hb h
    exact ⟨c, h1, h3, h2⟩

end Model

end Mixed.Pf

#print axioms Mixed.Pf.case2_existsN
#print axioms Mixed.Pf.getNext_existsX
#print axioms Mixed.Pf.prodSeq_existsX
#print axioms Mixed.Pf.completeX
#print axioms Mixed.Pf.reported_iff_semX
