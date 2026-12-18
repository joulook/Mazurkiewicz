import Mazurkiewicz.Induction.ErrCheck

/-!
# `CheckE`: transfer through the error encoding

`induction-popl`, `dpor.tex`, def:errenc and lem:errenc, used for the proof
of cor:enum (1) with tests on graphs with error events
(`ErrCheckSound.lean`). The differences from the paper are listed in
`ErrCheck.lean`.

* `EGraph.psi_memOf`: the memory of `Ψ(E)`: `v_e` at the marker of an erred
  thread, the memory of `E` elsewhere (`errMem`). Used for `conf ∘ α = h` of
  the lifted abstraction on every execution, erred or not.
* `psiInv_init`: `Ψ⁻¹(G_init) = G_init`.
* Composition with an error-free prefix: `comp_psi` and `psiInv_comp`. They
  assume that the prefix `G` has no event on a marker (so no error event):
  `G ⊙ Ψ(F) = Ψ(G ⊙ F)` and `Ψ⁻¹(G ⊙ H) = ⟨G, ∅⟩ ⊙ Ψ⁻¹(H)` for `H ∈ D̂`.
  With an erred prefix the second equation is false in general (an encoded
  composition puts later writes of an erred thread after its marker write);
  it is not stated.
* `errs_eq_empty_of_mem`: if `Bad_err` is `α`-determined by `Abad` and
  `B ∩ Abad = ∅`, every execution `E` with `α E ∈ B` has no error event. So
  every prefix at which an obligation is checked is error-free.
* `SAbstraction.lift`: the abstraction of `Q̂` on `A × Finset Tid`,
  `α̂ H = (α(Ψ⁻¹ H), errs(Ψ⁻¹ H))`; the second component gives the memory
  at the markers. `SAbstraction.lift_determines`: `BadMark` is
  `α̂`-determined by the first component.
-/

namespace Trust

variable (m : Markers) {Q : SProgram} {A : Type}

/-! ### The memory of `Ψ(E)` -/

/-- The memory `μ` with `v_e` at the markers of the threads of `s`. -/
def errMem (s : Finset Tid) (μ : Loc → Val) (x : Loc) : Val :=
  match m.own x with
  | some t => if t ∈ s then m.ve else μ x
  | none => μ x

/-- The memory of `Ψ(E)`. -/
theorem EGraph.psi_memOf {E : EGraph} (hE : DTail m E) :
    (E.psi m).memOf = errMem m E.errs E.G.memOf := by
  funext x
  have hv : (E.psi m).valAt = E.G.valAt := Graph.valAt_congr rfl
  have hco : (E.psi m).co x = (match m.own x with
      | some t => if t ∈ E.errs then [E.mark m t] else []
      | none => []) ++ E.G.co x := rfl
  unfold Graph.memOf Graph.maxWrite errMem
  rw [hv, hco]
  cases hown : m.own x with
  | none => simp
  | some t =>
    have hnil : E.G.co x = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr (fun e he => ?_)
      obtain ⟨hev, v, hv⟩ := (hE.1.co_mem x e).mp he
      have := hE.2 e hev
      rw [TEv.loc, hv] at this
      rw [show (Act.write x v).loc = x from rfl, hown] at this
      cases this
    by_cases ht : t ∈ E.errs
    · simp [ht, hnil, Graph.valAt, EGraph.mark]
    · simp [ht, hnil]

/-! ### The initial graph -/

theorem psiInv_init (μ : Loc → Val) : (Graph.init μ).psiInv m = EGraph.init μ := by
  have hD : DTail m (EGraph.init μ) := ⟨Graph.init_wf μ, fun e he => by
    simp [EGraph.init, Graph.init] at he⟩
  have h := psiInv_psi m hD
  rwa [show (EGraph.init μ).psi m = Graph.init μ from EGraph.psi_empty m _] at h

/-- `Ψ` of a graph without error events is its plain graph. -/
theorem EGraph.psi_of_errs_empty {E : EGraph} (h : E.errs = ∅) : E.psi m = E.G := by
  obtain ⟨G, s⟩ := E
  change s = ∅ at h
  subst h
  exact EGraph.psi_empty m G

/-! ### Composition with an error-free prefix -/

/-- `G ⊙ Ψ(F) = Ψ(G ⊙ F)` for a prefix `G` without events on markers. -/
theorem comp_psi {G : Graph} (hG : DTail m ⟨G, ∅⟩) {F : EGraph} (hF : F.G.Wf) :
    G.comp (F.psi m) = (EGraph.mk (G.comp F.G) F.errs).psi m := by
  have hmark : (EGraph.mk (G.comp F.G) F.errs).mark m = fun t => G.emb (F.mark m t) := by
    funext t
    simp [EGraph.mark, Graph.emb, Graph.comp_cnt hG.1]
  apply Graph.ext
  · rfl
  · change G.events ∪ (F.G.events ∪ F.errs.image (F.mark m)).image G.emb =
      (G.events ∪ F.G.events.image G.emb) ∪
        F.errs.image ((EGraph.mk (G.comp F.G) F.errs).mark m)
    rw [hmark, Finset.image_union, Finset.image_image, Finset.union_assoc]
    rfl
  · funext q
    change (if q ∈ G.events then G.rf q
      else if G.unemb q ∈ (F.psi m).events ∧ G.cnt q.tid ≤ q.idx then
        (F.G.rf (G.unemb q)).map (G.embSrc q.loc) else none) =
      (if q ∈ G.events then G.rf q
      else if G.unemb q ∈ F.G.events ∧ G.cnt q.tid ≤ q.idx then
        (F.G.rf (G.unemb q)).map (G.embSrc q.loc) else none)
    by_cases h1 : q ∈ G.events
    · simp only [h1, ite_true]
    · simp only [h1, ite_false]
      by_cases h2 : G.unemb q ∈ F.G.events
      · have h2' : G.unemb q ∈ (F.psi m).events :=
          (EGraph.mem_psi_events m).mpr (Or.inl h2)
        simp only [h2, h2', true_and]
      · rw [hF.rf_none _ (Or.inl h2)]
        simp
  · funext x
    change G.co x ++ ((match m.own x with
        | some t => if t ∈ F.errs then [F.mark m t] else []
        | none => []) ++ F.G.co x).map G.emb =
      (match m.own x with
        | some t => if t ∈ F.errs then [(EGraph.mk (G.comp F.G) F.errs).mark m t] else []
        | none => []) ++ (G.co x ++ (F.G.co x).map G.emb)
    cases hown : m.own x with
    | none => simp
    | some t =>
      have hnil : G.co x = [] := by
        refine List.eq_nil_iff_forall_not_mem.mpr (fun e he => ?_)
        obtain ⟨hev, v, hv⟩ := (hG.1.co_mem x e).mp he
        have := hG.2 e hev
        rw [TEv.loc, hv] at this
        rw [show (Act.write x v).loc = x from rfl, hown] at this
        cases this
      rw [hnil, hmark]
      by_cases ht : t ∈ F.errs <;> simp [ht]

/-- `Ψ⁻¹(G ⊙ H) = ⟨G, ∅⟩ ⊙ Ψ⁻¹(H)` for a prefix `G` without events on
markers and `H ∈ D̂`. -/
theorem psiInv_comp {G : Graph} (hG : DTail m ⟨G, ∅⟩) {H : Graph} (hH : DHatTail m H) :
    (G.comp H).psiInv m = (EGraph.mk G ∅).comp (H.psiInv m) := by
  have hD := psiInv_dTail m hH
  have hD' : DTail m ⟨G.comp (H.psiInv m).G, (H.psiInv m).errs⟩ := by
    refine ⟨Graph.comp_wf hG.1 hD.1, fun e he => ?_⟩
    rcases Finset.mem_union.mp he with h | h
    · exact hG.2 e h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
      exact hD.2 a ha
  have h1 : G.comp H = (EGraph.mk (G.comp (H.psiInv m).G) (H.psiInv m).errs).psi m := by
    conv_lhs => rw [← psi_psiInv m hH]
    exact comp_psi m hG hD.1
  rw [h1, psiInv_psi m hD']
  exact EGraph.ext rfl (Finset.empty_union _).symm

/-! ### Prefixes at which obligations are checked are error-free -/

/-- If `Bad_err` is `α`-determined by `Abad` and `B` is disjoint from `Abad`,
an execution whose value is in `B` has no error event. -/
theorem errs_eq_empty_of_mem {Abs : SAbstraction Q A} {abad : A → Bool}
    (hdet : Abs.Determines BadErr {a | abad a = true}) {B : List A}
    (hdisj : ∀ b ∈ B, abad b = false) {E : EGraph} (hE : Q.ExecESC E) (hb : Abs.α E ∈ B) :
    E.errs = ∅ := by
  by_contra hne
  have h : abad (Abs.α E) = true := (hdet E hE).mp (Finset.nonempty_iff_ne_empty.mpr hne)
  rw [hdisj _ hb] at h
  cases h

/-! ### The lifted abstraction of `Q̂` -/

/-- The abstraction of the encoding `Q̂` induced by an abstraction of `Q`:
`α̂ H = (α(Ψ⁻¹ H), errs(Ψ⁻¹ H))`. -/
def SAbstraction.lift (hQ : Q.NoMark m) (Abs : SAbstraction Q A) :
    Abstraction (Q.enc m) (A × Finset Tid) where
  α := fun H => (Abs.α (H.psiInv m), (H.psiInv m).errs)
  u := fun p => Abs.u p.1
  μ := fun p => errMem m p.2 (Abs.μ p.1)
  hconf := by
    intro H hH
    obtain ⟨hE, hpsi⟩ := execSC_enc m hQ hH
    have hD := hE.2.1.dTail m hQ hE.1
    obtain ⟨h1, h2⟩ := Abs.hconf _ hE
    refine ⟨fun t ht x => ?_, ?_⟩
    · have htr : H.trace t = (H.psiInv m).trace t := by
        rw [← psi_trace m hE.1 t, hpsi]
      change (Q.step t (Abs.u (Abs.α (H.psiInv m)) t ++ x)).map (SAct.enc m t) =
        (Q.step t (H.trace t ++ x)).map (SAct.enc m t)
      rw [h1 t ht x, htr]
    · have hmem : H.memOf = ((H.psiInv m).psi m).memOf := by rw [hpsi]
      change errMem m (H.psiInv m).errs (Abs.μ (Abs.α (H.psiInv m))) = H.memOf
      rw [h2, hmem, EGraph.psi_memOf m hD]

/-- `BadMark` is determined by the first component of the lifted
abstraction. -/
theorem SAbstraction.lift_determines (hQ : Q.NoMark m) (Abs : SAbstraction Q A)
    {abad : A → Bool} (hdet : Abs.Determines BadErr {a | abad a = true}) :
    (Abs.lift m hQ).Determines (BadMark m) {p | abad p.1 = true} := by
  intro H hH
  obtain ⟨hE, -⟩ := execSC_enc m hQ hH
  have hD := exec_enc_dHatTail m hQ hH.1 hH.2.1
  refine Iff.trans ?_ (hdet _ hE)
  constructor
  · rintro ⟨e, he, hm⟩
    obtain ⟨t, ht⟩ := m.isMark_eq_true_iff.mp hm
    exact ⟨t, (mem_psiInv_errs hD).mpr ⟨e, he, ht⟩⟩
  · rintro ⟨t, ht⟩
    obtain ⟨e, he, hown⟩ := (mem_psiInv_errs hD).mp ht
    exact ⟨e, he, m.isMark_eq_true_iff.mpr ⟨t, hown⟩⟩

end Trust
