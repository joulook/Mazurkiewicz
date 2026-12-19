import Mazurkiewicz.Induction.ErrEnc

/-!
# cor:errenc: optimality from well-formed outputs

`induction-popl`, `dpor.tex`, cor:errenc (dpor.tex:677), the optimality part.

## Paper items covered

* cor:errenc (dpor.tex:677-688), "optimal": `encEnum_optimal_wf`. The enumerator `encEnum`
  of `Induction/ErrEnc.lean` lists no graph twice when `E₁` is optimal and its outputs are
  well-formed graphs (`Enumerator.WfOut`). Neither soundness of `E₁` nor `Q.NoMark m` is
  assumed.
* `Enumerator.Sound.wfOut`: a sound enumerator has well-formed outputs, so
  `encEnum_optimal_wf` implies the older `encEnum_optimal`.
* `psiInv_injOn`: `Ψ⁻¹` is injective on `D̂` (for trailing marker writes), the injectivity of
  the proof of cor:errenc (dpor.tex:687).

## Differences from the paper

* "complete (sound, optimal)" in cor:errenc is read as three separate transfers: a complete
  `E₁` gives a complete `encEnum` (`encEnum_complete`), a sound one a sound one
  (`encEnum_sound`), an optimal one an optimal one (`encEnum_optimal_wf`, here).
  Completeness and soundness keep the hypothesis `Q.NoMark m` (the condition on the `λ_t` of
  def:errenc); optimality does not need it, since `Ψ⁻¹` is injective on `D̂` by `psi_psiInv`.
* Optimality takes `E₁.WfOut`: every listed graph is well-formed. def:enumerator
  (dpor.tex:216) outputs "a finite list of graphs" and a graph is well-formed by def:graph
  (prelim.tex:114); a Lean `Graph` value need not be. `WfOut` renders that output type; it
  is implied by soundness. The decoder `encEnum` does not test well-formedness: `rf` and
  `co` are functions on all events and locations, and any terminating test can miss a
  corruption at an argument it does not query (`restrict` resets `rf` at events outside the
  graph, so such a corruption disappears under `Ψ⁻¹`). Without `WfOut`, two listed graphs
  that differ only there get the same result from the marker test and have the same `Ψ⁻¹`; a
  counterexample along these lines is not formalised.
* `Val = ℕ`, and an enumerator takes the bound `n` as an explicit argument (inherited from
  `Induction/ErrEnc.lean`).
* The marker test `dHatTailB` (the `DHatTail` set) also requires the marker write to be the
  last event of its thread, which is narrower than `D̂` (dpor.tex:625). This affects only
  which outputs of an unsound `E₁` are dropped (see `Induction/ErrEnc.lean`).
* "effectively given" has no Lean counterpart.

## Conventions

Namespace `Trust`, the markers `m : Markers` explicit, as in `Induction/ErrEnc.lean`.
-/

namespace Trust

variable (m : Markers) {Q : SProgram}

/-- The outputs of an enumerator are well-formed graphs (def:enumerator: "a finite list of
graphs"; def:graph: a graph is well-formed). Implied by soundness. -/
def Enumerator.WfOut (E : Enumerator) : Prop :=
  ∀ (P : Program) (n : ℕ), P.Bounded n → ∀ H ∈ E P n, H.Wf

theorem Enumerator.Sound.wfOut {E : Enumerator} (h : E.Sound) : E.WfOut :=
  fun P n hn H hH => (h P n hn H hH).1.1

/-- `Ψ⁻¹` is injective on `D̂` (for trailing marker writes). -/
theorem psiInv_injOn : Set.InjOn (Graph.psiInv m) {H | DHatTail m H} := by
  intro H hH H' hH' heq
  rw [← psi_psiInv m hH, ← psi_psiInv m hH', heq]

/-- `filterMap` keeps a duplicate-free list duplicate-free if `f` is injective on the kept
elements of the list. -/
theorem nodup_filterMap_of_injOn {α β : Type _} {f : α → Option β} {l : List α}
    (hl : l.Nodup)
    (h : ∀ a ∈ l, ∀ a' ∈ l, ∀ b, f a = some b → f a' = some b → a = a') :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    have ha := (List.nodup_cons.mp hl).1
    have ih' := ih (List.nodup_cons.mp hl).2
      (fun x hx y hy b h1 h2 => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
        b h1 h2)
    rw [List.filterMap_cons]
    cases hfa : f a with
    | none => exact ih'
    | some b =>
      refine List.nodup_cons.mpr ⟨fun hb => ?_, ih'⟩
      obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb
      have := h a List.mem_cons_self a' (List.mem_cons_of_mem _ ha') b hfa hfa'
      exact ha (this ▸ ha')

/-- cor:errenc, optimality, with soundness of `E₁` replaced by `WfOut`; `NoMark` is not
needed. -/
theorem encEnum_optimal_wf {E₁ : Enumerator} (hw : E₁.WfOut) (h₂ : E₁.Optimal) {n : ℕ}
    (hn : Q.Bounded n) : (encEnum m E₁ Q n).Nodup := by
  have hb := (Q.enc_bounded m n).mpr hn
  unfold encEnum
  refine nodup_filterMap_of_injOn (h₂ _ n hb) (fun H hH H' hH' E h1 h2 => ?_)
  have k1 : dHatTailB m H = true := by
    cases hc : dHatTailB m H <;> simp_all
  have k2 : dHatTailB m H' = true := by
    cases hc : dHatTailB m H' <;> simp_all
  have e1 : H.psiInv m = E := by simpa [k1] using h1
  have e2 : H'.psiInv m = E := by simpa [k2] using h2
  exact psiInv_injOn m ⟨hw _ n hb H hH, k1⟩ ⟨hw _ n hb H' hH', k2⟩ (e1.trans e2.symm)

end Trust
