import Mazurkiewicz.Induction.ErrCheckTransfer

/-!
# `CheckE`: soundness (cor:enum (1) with tests on graphs with error events)

`induction-popl`, `dpor.tex`, the paragraph after cor:errenc (lines 678-695):
"If `P` is simple and does not use the locations `λ_t`, the programs `Q^b|κ`
of cor:enum are of this kind. The tests of `Check` are made on the graphs with
error events, so `Bad_err`, which is extension-closed, is covered."

* Reading R1: `CheckE` (`ErrCheck.lean`) enumerates graphs with error events
  and evaluates `f` and `abad` on them (for cor:errenc: on the decoded graphs
  `Ψ⁻¹(H)`). `check_sound_err` (`ErrEnc.lean`), with its tests on the encoded
  graphs of `Q̂`, is a related reduction, not that paragraph's checker.
* `checkE_sound_of_complete`: cor:enum (1) for any enumerator complete on a
  class `C` that contains the budget programs `Q^b|κ` of the elements of `B`.
  `checkE_sound`: the instance of the paragraph, the enumerator of cor:errenc
  with the explorer of TruSt, complete on `NoMark m`.
* `checkItemsE_encEnum`: for a sound plain enumerator the triples of
  `CheckE` with `encEnum` are the triples of `Check` on `Q̂` decoded by
  `Ψ⁻¹`; hence the counts agree (`checkE_count_encEnum`), and so do the
  verdicts if the tests agree through `Ψ⁻¹` (`checkE_fst_encEnum`).
* Proof: through the encoding, with the lifted abstraction
  `SAbstraction.lift` of `Q̂` and `Abstraction.ksound`. By
  `errs_eq_empty_of_mem` every prefix at which an obligation is checked is
  error-free, so the composition lemma `psiInv_comp` for error-free prefixes
  suffices. The markers do not occur in the conclusions, but `NoMark m` is a
  hypothesis of both theorems. For `checkE_sound_of_complete` this is stronger
  than cor:enum (1), which has no condition on markers: the theorem does not
  apply to a program that satisfies `NoMark m` for no `m` (for example the
  bounded program that reads `0` and then reads the value read), even with an
  enumerator complete on all simple programs. A proof without markers would
  go through `plainOf` (`ErrProp.lean`); it is not done.

Differences from the paper (the full list is in `ErrCheck.lean`): simple
programs; `ExecESC` instead of step-reachable graphs; `NoMark m`; `Bad_err`
only; cor:enum (1) only; `Loc = Val = ℕ`; an infinite injective marker range,
inactive thread identifiers included; `SProgram.stop` forbids only the
immediate `none` continuation and asks no prefix-closed domains; trailing
errors only, not all of `D`/`D̂`; executability relative to executable
supplied functions (`SEnumerator` alone does not formalise "effectively
given"). The abstraction is not assumed compositional (as `check_sound`).
-/

namespace Trust

open Program

variable (m : Markers) {Q : SProgram} {A : Type}

/-! ### Soundness -/

/-- cor:enum (1) for a simple program, tests on graphs with error events, for
any enumerator complete on a class that contains the budget programs. The
hypothesis `hQ : Q.NoMark m` is not in cor:enum (1): it comes from the proof
through the encoding, and makes this statement narrower than the paper's
(see the module docstring). -/
theorem checkE_sound_of_complete [DecidableEq A] (hQ : Q.NoMark m)
    {En : SEnumerator} {C : SProgram → Prop} (hEn : En.CompleteOn C)
    (Abs : SAbstraction Q A) {abad : A → Bool}
    (hdet : Abs.Determines BadErr {a | abad a = true})
    {B : List A} {K : ℕ} (hC : ∀ b ∈ B, ∀ κ, IsBudget Q.threads K κ →
      C ((Q.residual (Abs.u b) (Abs.μ b)).trunc κ))
    (hinit : Abs.α (EGraph.init Q.mem) ∈ B) (hdisj : ∀ b ∈ B, abad b = false)
    (hK : 1 ≤ K) (f : A → EGraph → A)
    (hf : ∀ E, Q.ExecESC E → Abs.α E ∈ B →
      ∀ F, (Q.residual E.trace E.G.memOf).ExecESC F → F.size ≤ K + 1 →
        f (Abs.α E) F = Abs.α (E.comp F))
    (hacc : (CheckE En Q B abad Abs.u Abs.μ f K).1 = true) : Q.SafeE BadErr := by
  have hall : (checkItemsE En Q B Abs.u Abs.μ K).all
      (fun x => checkOKE B abad f K x.1 x.2.2) = true := by
    rw [← checkE_fst]
    exact hacc
  rw [safeE_badErr_iff m hQ]
  by_cases hne : Q.threads = []
  · -- no thread: no reachable graph has an event
    rintro H hH ⟨e, he, -⟩
    have hHE : ExecSC (Q.enc m) H := greach_iff.mp hH
    have ht : e.tid ∈ Q.threads := hHE.2.1.tid_mem hHE.1 he
    rw [hne] at ht
    cases ht
  · have hdet' := Abs.lift_determines m hQ hdet
    refine (Abs.lift m hQ).ksound (B := {p | p.1 ∈ B}) hdet' hK ⟨?_, fun H hH hα => ?_⟩
    · change Abs.α ((Graph.init Q.mem).psiInv m) ∈ B
      rw [psiInv_init]
      exact hinit
    · have hne' : (Q.enc m).threads ≠ [] := hne
      refine ((Abs.lift m hQ).stepOK_iff_full hne' hdet' (badMark_extClosed m _)
        (fun p hp h => ?_) hH).mpr ?_
      · have h' : abad p.1 = true := h
        have hp' : p.1 ∈ B := hp
        rw [hdisj _ hp'] at h'
        cases h'
      · intro κ hκ F hF
        have hα' : Abs.α (H.psiInv m) ∈ B := hα
        obtain ⟨hE, hpsi⟩ := execSC_enc m hQ hH
        -- the prefix is error-free
        have herr := errs_eq_empty_of_mem hdet hdisj hE hα'
        have hEG : (H.psiInv m).G = H :=
          (EGraph.psi_of_errs_empty m herr).symm.trans hpsi
        have hE0 : H.psiInv m = ⟨H, ∅⟩ := EGraph.ext hEG herr
        have htr : (H.psiInv m).trace = H.trace := by
          funext t
          simp [EGraph.trace, herr, hEG]
        -- the encoded budget program is the encoding of the budget program
        have hκ' : IsBudget ((Q.enc m).residual H.trace H.memOf).threads K κ := hκ
        have hsz : F.size ≤ K + 1 := size_le_of_exec_trunc hκ' hF.1
        have hprog : ((Q.residual (H.psiInv m).trace (H.psiInv m).G.memOf).trunc κ).enc m =
            ((Q.enc m).residual H.trace H.memOf).trunc κ := by
          rw [SProgram.enc_residual_trunc, htr, hEG]
        rw [← hprog] at hF
        have hNR := hQ.residual_trunc m (H.psiInv m).trace (H.psiInv m).G.memOf κ
        have hFE := (fullSC_enc m hNR hF).1
        have hD := exec_enc_dHatTail m hNR hF.1.1 hF.1.2.1
        have hsz' : (F.psiInv m).size ≤ K + 1 := by
          rw [size_psiInv m hD]
          exact hsz
        -- the decoded graph is tested by `CheckE`
        have hres := Abs.res_eq hE
        have hCb := hC _ hα' κ hκ
        rw [hres] at hCb
        have hin := checkItemsE_complete hEn hα' hκ (u := Abs.u) (μ := Abs.μ)
          (by rw [hres]; exact hCb) (by rw [hres]; exact hFE) hsz'
        have hok : checkOKE B abad f K (Abs.α (H.psiInv m)) (F.psiInv m) = true :=
          List.all_eq_true.mp hall _ hin
        have hfeq := hf _ hE hα' (F.psiInv m) hFE.1.of_trunc hsz'
        -- the decoded composition
        have hcomp : (H.comp F).psiInv m = (H.psiInv m).comp (F.psiInv m) := by
          have hD0 : DTail m ⟨H, ∅⟩ := hE0 ▸ hE.2.1.dTail m hQ hE.1
          rw [hE0]
          exact psiInv_comp m hD0 hD
        unfold checkOKE at hok
        rw [hfeq, size_psiInv m hD, ← hcomp] at hok
        refine ⟨fun h => ?_, fun h hb => ?_⟩
        · change Abs.α ((H.comp F).psiInv m) ∈ B
          rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at hok
          exact of_decide_eq_true hok
        · have hb' : abad (Abs.α ((H.comp F).psiInv m)) = true := hb
          have hne'' : ¬ F.size = K + 1 := by omega
          rw [ite_eq_right_of_eq_false _ _ (eq_false hne''), hb'] at hok
          cases hok

/-- The same with the enumerator of cor:errenc and the explorer of TruSt
(dpor.tex, the paragraph after cor:errenc). -/
theorem checkE_sound [DecidableEq A] (hQ : Q.NoMark m) (Abs : SAbstraction Q A)
    {abad : A → Bool} (hdet : Abs.Determines BadErr {a | abad a = true})
    {B : List A} (hinit : Abs.α (EGraph.init Q.mem) ∈ B) (hdisj : ∀ b ∈ B, abad b = false)
    {K : ℕ} (hK : 1 ≤ K) (f : A → EGraph → A)
    (hf : ∀ E, Q.ExecESC E → Abs.α E ∈ B →
      ∀ F, (Q.residual E.trace E.G.memOf).ExecESC F → F.size ≤ K + 1 →
        f (Abs.α E) F = Abs.α (E.comp F))
    (hacc : (CheckE (encEnum m exploreC) Q B abad Abs.u Abs.μ f K).1 = true) :
    Q.SafeE BadErr :=
  checkE_sound_of_complete m hQ (encEnum_completeOn m) Abs hdet
    (fun _ _ _ _ => hQ.residual_trunc m _ _ _) hinit hdisj hK f hf hacc

/-! ### Relation to `Check` on the encoding -/

private theorem flatMap_congr_of_mem {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, f a = g a) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

/-- For a sound enumerator, the triples of `CheckE` with the enumerator of
cor:errenc are the triples of `Check` on `Q̂` with `Ψ⁻¹` applied. -/
theorem checkItemsE_encEnum {E₁ : Enumerator} (h₁ : E₁.Sound) (hQ : Q.NoMark m)
    (B : List A) (u : A → Tid → List (Option Val)) (μ : A → Loc → Val) (K : ℕ) :
    checkItemsE (encEnum m E₁) Q B u μ K =
      (checkItems E₁ (Q.enc m) B u μ K).map (fun x => (x.1, x.2.1, x.2.2.psiInv m)) := by
  unfold checkItemsE checkItems
  rw [List.map_flatMap]
  refine flatMap_congr_of_mem (fun b _ => ?_)
  rw [List.map_flatMap]
  refine flatMap_congr_of_mem (fun κ hκ => ?_)
  have hκ' := (mem_budgets Q.threads_nodup).mp hκ
  have hNR := hQ.residual_trunc m (u b) (μ b) κ
  have hbd := SProgram.trunc_bounded (Q.residual (u b) (μ b)) hκ'.le
  rw [encEnum_eq_map m h₁ hNR hbd, ← SProgram.enc_residual_trunc, List.filter_map,
    List.map_map, List.map_map]
  rw [List.filter_congr (fun H hH => ?_)]
  · rfl
  · have hF := h₁ _ K ((SProgram.enc_bounded m _ K).mpr hbd) H hH
    have hD := exec_enc_dHatTail m hNR hF.1.1 hF.1.2.1
    simp only [Function.comp, size_psiInv m hD]

/-- Hence `CheckE` evaluates `f` as often as `Check` on the encoding. -/
theorem checkE_count_encEnum [DecidableEq A] {E₁ : Enumerator} (h₁ : E₁.Sound)
    (hQ : Q.NoMark m) (B : List A) (abad : A → Bool) (u : A → Tid → List (Option Val))
    (μ : A → Loc → Val) (f : A → EGraph → A) (f' : A → Graph → A) (abad' : A → Bool) (K : ℕ) :
    (CheckE (encEnum m E₁) Q B abad u μ f K).2 = (Check E₁ (Q.enc m) B abad' u μ f' K).2 := by
  rw [checkE_count, check_count, checkItemsE_encEnum m h₁ hQ, List.length_map]

/-- If the tests agree through `Ψ⁻¹`, `CheckE` and `Check` on the encoding
give the same verdict. -/
theorem checkE_fst_encEnum [DecidableEq A] {E₁ : Enumerator} (h₁ : E₁.Sound)
    (hQ : Q.NoMark m) (B : List A) (abad : A → Bool) (u : A → Tid → List (Option Val))
    (μ : A → Loc → Val) (f : A → EGraph → A) (abad' : A → Bool) (f' : A → Graph → A) (K : ℕ)
    (hff : ∀ b ∈ B, ∀ κ, IsBudget Q.threads K κ → ∀ H,
      FullSC (((Q.enc m).residual (u b) (μ b)).trunc κ) H →
        checkOKE B abad f K b (H.psiInv m) = checkOK B abad' f' K b H) :
    (CheckE (encEnum m E₁) Q B abad u μ f K).1 = (Check E₁ (Q.enc m) B abad' u μ f' K).1 := by
  rw [checkE_fst, check_fst, checkItemsE_encEnum m h₁ hQ, List.all_map, Bool.eq_iff_iff,
    List.all_eq_true, List.all_eq_true]
  constructor
  · rintro h ⟨b, κ, H⟩ hx
    obtain ⟨hb, hκ, hF, -⟩ := mem_checkItems h₁ hx
    rw [← hff b hb κ hκ H hF]
    exact h _ hx
  · rintro h ⟨b, κ, H⟩ hx
    obtain ⟨hb, hκ, hF, -⟩ := mem_checkItems h₁ hx
    change checkOKE B abad f K b (H.psiInv m) = true
    rw [hff b hb κ hκ H hF]
    exact h _ hx

end Trust
