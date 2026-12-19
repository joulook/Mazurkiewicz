import Mazurkiewicz.Induction.MP.ErrSendTerm
import Mazurkiewicz.Induction.MP.CheckRun

/-!
# Message passing: enumeration through the error encoding (prop:must-enum, `Ψ` part)

`induction-popl`, `mp.tex`, prop:must-enum (mp.tex:520-530), the part on `Ψ⁻¹` (mp.tex:522) and
the "in particular" for `Q_b|κ` with "no send to `ν`" (mp.tex:528), for the graphs and programs
of the Must port. `Q̂'` (`Program.errEnc`) and `Ψ`, `Ψ⁻¹` (`Graph.psiE`, `Graph.psiEInv`) are in
`MP/ErrSend.lean`; the bijection on terminal executions (lem:mp-errenc, last clause) is in
`MP/ErrSendTerm.lean`.

## Paper items covered

* prop:must-enum, `Ψ` part (mp.tex:522): "applying `Ψ⁻¹` to the graphs reported for `Q̂'` gives
  `Term(Q')` without repetition". `psiEInv_enum` is the paper's argument as a transport theorem:
  any duplicate-free list enumerating exactly `Term(Q̂')` is mapped by `Ψ⁻¹` to a duplicate-free
  list enumerating exactly `Term(Q')`, under the side conditions of lem:mp-errenc (mp.tex:434-435).
* The same for the port's explorer: `runTerm_errEnc` (from `psiEInv_enum` and `runTerm_spec`).
* "in particular for `Q_b|κ`, if no action of `P` is a send to `ν`" (mp.tex:528): the side
  conditions for the budget programs of Section 6, `budgetProg_onlySends` (with the helper
  `res_onlySends`) and `budgetProg_noSendTo`.

## Differences from the paper

* Algorithm 1 of [Must] under ass:must (mp.tex:495-515) is replaced by the port's repaired explorer
  `runTerm` with the hypotheses of `runTerm_spec` (a decision procedure `consB` of `cons_asyn` on
  `Supp` graphs, a bound, a run without exhaustion); ass:must is not used. For the port the `Ψ`
  detour is not needed: its step function processes `error` events like other events, and
  `runTerm_spec` applies to `Q'` directly. `runTerm_errEnc` formalises the paper's argument, not a
  requirement of the port.
* Only the model `asyn` is treated (rem:mp-scope); `p2p` and `p2pSetting` are not. The setting
  `envSetting` of Section 6 restricts the two budget lemmas only; `psiEInv_enum` and
  `runTerm_errEnc` hold for every program with the two side conditions.
* Not stated here: that the decoded run on `Q̂'` is a permutation of a direct `runTerm` on `Q'`;
  a version with the fuel of `runTerm_fuel` in place of the hypothesis "no exhaustion"; the
  instance of `runTerm_errEnc` at the budget programs `Q_b|κ` (it follows from
  `budgetProg_onlySends`, `budgetProg_noSendTo` and the bound of the budget program); a version
  of `budgetProg_noSendTo` for unrealised `b` under a hypothesis on the seed words.
* "effectively given" (mp.tex:523) has no counterpart beyond `runTerm` being a Lean function.
* `budgetProg_noSendTo` assumes `Abs.Realised b`. The paper defines `Q_b` for realised `b` only
  (mp.tex:211, :310). A Lean `SAbs` is total: for an unrealised `b` the seed word `W b ν` is
  arbitrary and can contain a pair `(ν, v)`, so an unconditional version would be false.
* The remaining differences (tagged labels with a generic tag `m`, no initial memory, the broader
  program type, universal side conditions over `ℕ` thread identifiers) are those listed in
  `MP/ErrSend.lean` and `MP/ErrSendTerm.lean`.

## Conventions

Namespace `Must.Ind`, as `MP/ErrSend.lean`. An enumeration of a set of graphs is stated as in
`runTerm_spec`: `L.Nodup ∧ ∀ F, F ∈ L ↔ Term M R F`.
-/

namespace Must

namespace Ind

open Graph

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {m : Comm} {ν : Tid} {ve : Val}

/-! ### Transport of enumerations through `Ψ⁻¹` -/

/-- prop:must-enum, `Ψ` part (mp.tex:522), as a transport: `Ψ⁻¹` maps a duplicate-free list of
exactly the terminal executions of `Q̂'` to a duplicate-free list of exactly those of `Q'`. -/
theorem psiEInv_enum {P : Program Q} {L : List (Graph Q)} (hns : P.NoSendTo ν)
    (hos : P.OnlySends ν)
    (hL : L.Nodup ∧ ∀ H, H ∈ L ↔ Term Model.asyn (P.errEnc m ν ve) H) :
    (L.map (Graph.psiEInv m ν ve)).Nodup ∧
      ∀ F, F ∈ L.map (Graph.psiEInv m ν ve) ↔ Term Model.asyn P F := by
  refine ⟨hL.1.map_on fun H₁ h₁ H₂ h₂ he => ?_, fun F => ⟨?_, fun hF => ?_⟩⟩
  · rw [← (term_psiEInv hns hos ((hL.2 H₁).mp h₁)).2,
      ← (term_psiEInv hns hos ((hL.2 H₂).mp h₂)).2, he]
  · rintro hF
    obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hF
    exact (term_psiEInv hns hos ((hL.2 H).mp hH)).1
  · have hT := (psiE_bijOn_term (m := m) (ve := ve) hns hos).mapsTo hF
    refine List.mem_map.mpr ⟨_, (hL.2 _).mpr hT, ?_⟩
    have hX : ExecM Model.asyn P F := mreach_iff.mp hF.1
    exact psiEInv_psiE hns (eg_of_wf ((Model.asyn : Model Q).wf _ hX.2)) hX.1

/-- prop:must-enum, `Ψ` part, for the port's repaired explorer: run on `Q̂'`, decode with `Ψ⁻¹`;
a run without exhaustion gives `Term(Q')` without repetition. -/
theorem runTerm_errEnc [∀ (v : Val) (q : Q), Decidable (v ∈ q)] {consB : Graph Q → Bool}
    {T : Sel Q} {fuel k : ℕ} {P : Program Q}
    (hc : ∀ H : Graph Q, H.Supp → (consB H = true ↔ (Model.asyn : Model Q).cons H))
    (hb : P.Bounded k) (hns : P.NoSendTo ν) (hos : P.OnlySends ν)
    (hex : (runTerm consB T fuel (P.errEnc m ν ve)).exhausted = false) :
    (((runTerm consB T fuel (P.errEnc m ν ve)).reported.map Config.G).map
        (Graph.psiEInv m ν ve)).Nodup ∧
      ∀ F, F ∈ ((runTerm consB T fuel (P.errEnc m ν ve)).reported.map Config.G).map
        (Graph.psiEInv m ν ve) ↔ Term Model.asyn P F :=
  psiEInv_enum hns hos (runTerm_spec hc ((errEnc_bounded k).mpr hb) hex)

/-! ### "In particular": the budget programs of Section 6 (mp.tex:528) -/

variable {P : Program Q} {hν : ν ∉ P.threads} {hP : P.Tagged .asyn} {A : Type}

omit [DecidableEq Q] [Membership Val Q] in
/-- Helper: an action of a truncated program is an action of the program. -/
theorem trunc_step_eq_some {R : Program Q} {κ : Tid → ℕ} {t : Tid} {x : List (Option Val)}
    {l : Lab Q} (h : (R.trunc κ).step t x = some l) : R.step t x = some l := by
  change (if t ∈ R.threads ∧ x.length < κ t then R.step t x else none) = some l at h
  split_ifs at h
  exact h

/-- The environment thread of `Q_b` returns only sends. -/
theorem res_onlySends (Abs : SAbs (envSetting P ν hν hP) A) (b : A) :
    (Abs.res b).OnlySends ν := by
  intro x l h
  change (if ν ∈ P.threads then _ else if ν ∈ [ν] then
    prefixStep .asyn (Abs.W b ν) (fun _ => none) x else none) = some l at h
  simp only [hν, List.mem_singleton, ↓reduceIte] at h
  rcases prefixStep_cases h with ⟨-, hS⟩ | ⟨-, hp⟩
  · exact hS
  · cases hp

/-- The environment thread of `Q_b|κ` returns only sends. -/
theorem budgetProg_onlySends (Abs : SAbs (envSetting P ν hν hP) A) (b : A) (κ : Tid → ℕ) :
    (Abs.budgetProg b κ).OnlySends ν :=
  fun x l h => res_onlySends Abs b x l (trunc_step_eq_some h)

/-- "No send to `ν`" (mp.tex:528): if `P` has no send to `ν`, neither has `Q_b|κ` for a realised
`b` (its seed words are the unread sends of an execution of `P`). The paper defines `Q_b` for
realised `b` only (mp.tex:211, :310). For an unrealised `b` an unconditional version would be
false: an arbitrary seed word `W b ν` can contain a pair `(ν, v)`. -/
theorem budgetProg_noSendTo (Abs : SAbs (envSetting P ν hν hP) A) (hns : P.NoSendTo ν)
    {b : A} (hb : Abs.Realised b) (κ : Tid → ℕ) :
    (Abs.budgetProg b κ).NoSendTo ν := by
  intro t x m' v h
  replace h := trunc_step_eq_some h
  obtain ⟨G, hG, rfl⟩ := hb
  obtain ⟨-, -, ρ, hρ⟩ := Abs.hconf G hG
  -- a seed send to `ν` is the label of an event of `G`, hence an action of `P`
  have hseed : ∀ t' (j : ℕ) (hj : j < (Abs.W (Abs.α G) t').length),
      (Abs.W (Abs.α G) t')[j].1 ≠ ν := by
    intro t' j hj hd
    have hmem := (Graph.mem_US _).mp (hρ.mem t' j hj)
    have hlab := hρ.lab t' j hj
    have hE := hG.1 _ hmem.1
    rw [hlab] at hE
    simp only [seedLab, List.getElem?_eq_getElem hj] at hE
    rw [hd] at hE
    exact hns _ _ _ _ hE
  change (if t ∈ P.threads then
      prefixStep .asyn (Abs.W (Abs.α G) t) (fun y => P.step t (Abs.u (Abs.α G) t ++ y)) x
    else if t ∈ [ν] then prefixStep .asyn (Abs.W (Abs.α G) t) (fun _ => none) x else none) =
      some (.send m' ν v) at h
  have hcase : ∀ {p : List (Option Val) → Option (Lab Q)},
      (∀ y, p y ≠ some (.send m' ν v)) →
      prefixStep .asyn (Abs.W (Abs.α G) t) p x ≠ some (.send m' ν v) := by
    intro p hp hx
    rcases Nat.lt_or_ge x.length (Abs.W (Abs.α G) t).length with hl | hl
    · rw [prefixStep_of_lt hl] at hx
      simp only [Option.some.injEq, Lab.send.injEq] at hx
      exact hseed t _ hl hx.2.1
    · rw [prefixStep_of_le hl] at hx
      exact hp _ hx
  split_ifs at h
  · exact hcase (fun y => hns t _ m' v) h
  · exact hcase (fun y => by simp) h

end Ind

end Must
