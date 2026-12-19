import Mazurkiewicz.Induction.Decide.Reach
import Mazurkiewicz.Induction.MonoExample
import Mazurkiewicz.Induction.ToggleExample

/-!
# Deciding the obligations of cor:finite and cor:barfinite

`induction-popl`, `bridge.tex`, cor:finite, and `cuts.tex`, cor:barfinite: the
decidability halves, for plain programs under SC, in executable form.

* cor:finite. `oblProg P u μ K b` is the obligation program
  `P^{b,K} = (P_{conf(b)})|_K` (every thread truncated after `K` events) and
  `oblBadB B abad f K b` the Boolean test of
  `Bad^{b,K}_f = {H | (|H| = K+1 ∧ f(b,H) ∉ B) ∨ (|H| ≤ K ∧ f(b,H) ∈ Abad)}`.
  `finiteCheck` runs `safeB` (prop:bounded-decidable, `Decide/Reach.lean`) on
  `P^{b,K}` with the bound `K`, for every `b ∈ B`. `finiteCheck_iff`: it
  accepts iff every `P^{b,K}` is safe for `Bad^{b,K}_f` under SC ("it is
  decidable whether ..."). `Abstraction.safe_of_finiteCheck`: acceptance gives
  safety of `P` ("and if yes, `P` is safe"), through `safe_of_obligations`.
  `Abstraction.finiteCheck_of_kinductive`: a `K`-inductive list of realised
  values is accepted (rem:scope (ii), completeness up to unrealised values).
* cor:barfinite. `barDecide` is the printed test of cor:barfinite: for every
  `b ∈ B` and every `H ∈ Reach_SC(Q^b)` with `|H| ≤ N + 1`, (1) if `H` is on
  the boundary of `Bar_b` (in `Bar_b` and reached by one maximal step from a
  reachable graph outside `Bar_b`), then `f(b,H) ∈ B`; (2) if `H ∉ Bar_b`, then
  `f(b,H) ∉ Abad`. (2) is tested on the configurations of `reachC Q^b (N+1)`;
  (1) on every crossing, enumerated from the source side: a configuration of
  `reachC Q^b N` outside the bar and each of its `succC` successors in the bar.
  `barDecide_iff` states the decided property; `Abstraction.safe_of_barDecide`
  is the safety half (with `G_0^b ∉ Bar_b` and depth at most `N` as
  hypotheses, as printed), through `safe_of_bar_obligations`.

`barDecide` and `CheckBar` (`Induction/BarCheck.lean`). `CheckBar` traverses
only the derivations that stay outside the bar, so it tests (2) only at graphs
reached through such derivations, while the printed test asks (2) at every
reachable graph outside the bar.

* `checkBar_iff_barDecide`: for bars closed under extension (`BarExtClosed`)
  and of depth at most `N` (`DepthLe`), `CheckBar` accepts iff
  `G_0^b ∉ Bar_b` for every `b ∈ B` and `barDecide` accepts. (The direction
  from `CheckBar` uses extension closure only; the other uses `DepthLe` only.)
* `checkBar_of_barDecide`: under `G_0^b ∉ Bar_b` (`h0`) and `DepthLe`, without
  extension closure, acceptance of `barDecide` gives acceptance of `CheckBar`.
  Without these hypotheses `barDecide` acceptance need not give `CheckBar`
  acceptance (`CheckBar` rejects when `G_0^b` is in the bar, and when a graph
  outside the bar with a successor is reached with no fuel left).
* For a bar not closed under extension the printed test is strictly stronger
  than `CheckBar`, under the shared hypotheses `h0` and `DepthLe`. Example (not
  formalised; checked by hand): one thread that writes twice, so the reachable
  graphs of `Q^b` are `G_0 → H_1 → H_2` of sizes 1, 2, 3; `B = {b}` (a
  singleton); `N = 3`, so `DepthLe` holds vacuously (no reachable graph has
  size 4); `Bar_b = {H_1}`, so `G_0 ∉ Bar_b`; `f(b,G_0) ∉ Abad`,
  `f(b,H_1) = b ∈ B`, `f(b,H_2) ∈ Abad`. `CheckBar` tests `G_0` (outside the
  bar, `f(b,G_0) ∉ Abad`), enters the bar at `H_1` (`f(b,H_1) ∈ B`) and does
  not extend it: it accepts. `H_2` is reachable, outside the bar, of size
  `3 ≤ N + 1`, and `f(b,H_2) ∈ Abad`: (2) fails and `barDecide` rejects.
  (`H_2` is reachable only through the bar.) Both procedures are sound
  (`checkBar_sound`, `Abstraction.safe_of_barDecide`).

What is restricted with respect to the paper.

* The model is SC only and the programs are plain (read and write labels
  only), as in `Decide/Reach.lean`.
* The Lean interface asks `DecidableEq A` on all of `A` (the paper: decidable
  membership in `B`); `B` is a `List`, `Abad` a Boolean function `abad`, the
  bars Boolean functions `barB : A → Graph → Bool` (the paper: decidable sets).
  The functions `u`, `μ` (condition (1) of cor:finite, the abstraction's
  `Abs.u`, `Abs.μ`) and `f` are given on all of `A`; only their values at
  `b ∈ B` are used. "`f` total computable" is not a hypothesis; it is needed
  only to run the procedures.
* `hf` (condition (2)) is stated for graphs `G` with `α G ∈ B`, as in
  `safe_of_obligations`; compositionality and `Abad ∩ B = ∅` are not needed.
  The abstraction `α` is total on graphs (`Induction/KInductive.lean`);
  `Val = Loc = ℕ` and thread identifiers are natural numbers (as in
  `Decide/Reach.lean`).
* Zero bounds: `Abstraction.safe_of_finiteCheck` asks `1 ≤ K`;
  `Abstraction.finiteCheck_of_kinductive` allows `K = 0`. No `1 ≤ N` is asked:
  in `Abstraction.safe_of_barDecide` it follows from `hinit`, `h0` and `hd`.
* `Abstraction.finiteCheck_of_kinductive` is the case of rem:scope (ii) where
  every value of `B` is realised; the finer claim (a failing obligation of a
  `K`-inductive set belongs to an unrealised value) is not stated.
* The separation example above separates the two tests; it is not an
  instance of all hypotheses of the safety theorems.
* `finiteCheck`, `barDecide` are executable procedures relative to executable
  implementations of all supplied functions and decision instances (here:
  `P.step`, `abad`, `u`, `μ`, `f`, `barB` and the `DecidableEq A` instance).
  The theorems prove their exact logical specifications; they do not
  formalize computability of arbitrary inputs or a machine encoding.
* No `Program.Bounded` hypothesis is needed: `finiteCheck_iff` and
  `barDecide_iff` are unconditional. The obligation programs are bounded by
  `K` by construction (`trunc_bounded`), and the property decided by
  `barDecide` mentions only graphs of size at most `N + 1`.
* `safeB` inspects the graphs of `P^{b,K}` of size up to `1 + K·|threads|`;
  `Bad^{b,K}_f` contains none above `K + 1`, so fewer would do (an
  optimisation with the same `iff`, not done).
-/

namespace Trust

open Program

section

variable {A : Type} [DecidableEq A]

/-! ### cor:finite, decidability half -/

/-- The obligation program `P^{b,K}`: the residual program of `b`, every thread
truncated after `K` events. -/
def oblProg (P : Program) (u : A → Tid → List (Option Val)) (μ : A → Loc → Val) (K : ℕ)
    (b : A) : Program :=
  (P.residual (u b) (μ b)).trunc (fun _ => K)

/-- The test of the obligation property `Bad^{b,K}_f`. -/
def oblBadB (B : List A) (abad : A → Bool) (f : A → Graph → A) (K : ℕ) (b : A)
    (H : Graph) : Bool :=
  (decide (H.size = K + 1) && !decide (f b H ∈ B)) || (decide (H.size ≤ K) && abad (f b H))

/-- cor:finite, the test: every obligation program is safe for its obligation
property, decided by `safeB` with the bound `K`. An executable procedure
relative to executable implementations of all supplied functions and decision
instances. The theorem (`finiteCheck_iff`) proves its exact logical
specification; it does not formalize computability of arbitrary inputs or a
machine encoding. -/
def finiteCheck (P : Program) (B : List A) (abad : A → Bool) (u : A → Tid → List (Option Val))
    (μ : A → Loc → Val) (f : A → Graph → A) (K : ℕ) : Bool :=
  B.all (fun b => safeB (oblProg P u μ K b) K (oblBadB B abad f K b))

omit [DecidableEq A] in
/-- The obligation programs are bounded by `K`. -/
theorem oblProg_bounded (P : Program) (u : A → Tid → List (Option Val)) (μ : A → Loc → Val)
    (K : ℕ) (b : A) : (oblProg P u μ K b).Bounded K :=
  Program.trunc_bounded (fun _ => Nat.le_refl K)

theorem oblBadB_eq_true {B : List A} {abad : A → Bool} {f : A → Graph → A} {K : ℕ} {b : A}
    {H : Graph} : oblBadB B abad f K b H = true ↔
      (H.size = K + 1 ∧ f b H ∉ B) ∨ (H.size ≤ K ∧ abad (f b H) = true) := by
  unfold oblBadB
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not]

/-- cor:finite, decidability: `finiteCheck` accepts iff every obligation
program is safe for its obligation property under SC. No bound on `P` is
needed: the obligation programs are bounded by `K`. -/
theorem finiteCheck_iff (P : Program) (B : List A) (abad : A → Bool)
    (u : A → Tid → List (Option Val)) (μ : A → Loc → Val) (f : A → Graph → A) (K : ℕ) :
    finiteCheck P B abad u μ f K = true ↔
      ∀ b ∈ B, Safe (oblProg P u μ K b) SC
        {H | (H.size = K + 1 ∧ f b H ∉ B) ∨ (H.size ≤ K ∧ abad (f b H) = true)} := by
  unfold finiteCheck
  rw [List.all_eq_true]
  refine forall₂_congr fun b _ => ?_
  rw [safeB_iff (oblProg_bounded P u μ K b)]
  have hset : {H | oblBadB B abad f K b H = true} =
      {H | (H.size = K + 1 ∧ f b H ∉ B) ∨ (H.size ≤ K ∧ abad (f b H) = true)} := by
    ext H
    exact oblBadB_eq_true
  rw [hset]

/-- cor:finite, "if yes, `P` is safe": acceptance of `finiteCheck` gives
safety. The test covers every `b ∈ B`, realised or not. -/
theorem Abstraction.safe_of_finiteCheck {P : Program} (Abs : Abstraction P A)
    {Bad : Set Graph} {abad : A → Bool}
    (hdet : Abs.Determines Bad {a | abad a = true}) {K : ℕ} (hK : 1 ≤ K) {B : List A}
    (hinit : Abs.α (Graph.init P.mem) ∈ B) (f : A → Graph → A)
    (hf : ∀ G, ExecSC P G → Abs.α G ∈ B → ∀ H, GReach (P.residual G.trace G.memOf) SC H →
      H.size ≤ K + 1 → f (Abs.α G) H = Abs.α (G.comp H))
    (hacc : finiteCheck P B abad Abs.u Abs.μ f K = true) : Safe P SC Bad :=
  Abs.safe_of_obligations (Abad := {a | abad a = true}) (B := {a | a ∈ B}) hdet hK hinit f hf
    (fun b hb => (finiteCheck_iff P B abad Abs.u Abs.μ f K).mp hacc b hb)

/-- rem:scope (ii): a `K`-inductive list of realised values is accepted by
`finiteCheck` (completeness up to unrealised values). -/
theorem Abstraction.finiteCheck_of_kinductive {P : Program} (Abs : Abstraction P A)
    {abad : A → Bool} {B : List A} {K : ℕ}
    (hB : Abs.KInductive {a | abad a = true} {a | a ∈ B} K)
    (hreal : ∀ b ∈ B, Abs.Realised b) (f : A → Graph → A)
    (hf : ∀ G, ExecSC P G → Abs.α G ∈ B → ∀ H, GReach (P.residual G.trace G.memOf) SC H →
      H.size ≤ K + 1 → f (Abs.α G) H = Abs.α (G.comp H)) :
    finiteCheck P B abad Abs.u Abs.μ f K = true := by
  refine (finiteCheck_iff P B abad Abs.u Abs.μ f K).mpr fun b hb H hH hbad => ?_
  obtain ⟨G, hG, rfl⟩ := hreal b hb
  have hH' : GReach ((P.residual G.trace G.memOf).trunc (fun _ => K)) SC H := by
    rw [← Abs.res_eq hG]
    exact hH
  obtain ⟨hr, -⟩ := greach_trunc_iff.mp hH'
  obtain ⟨h1, h2⟩ := hB.2 G hG hb H hr
  rcases hbad with ⟨hsz, hnot⟩ | ⟨hsz, hab⟩
  · rw [hf G hG hb H hr (by omega)] at hnot
    exact hnot (h1 hsz)
  · rw [hf G hG hb H hr (by omega)] at hab
    exact h2 hsz hab

/-! ### cor:barfinite, decidability half -/

/-- cor:barfinite, the printed test: (2) at every configuration outside the bar
that is reached by at most `N` maximal steps (intermediate graphs may be in
the bar); (1) at every crossing: a step into the bar whose source is outside
the bar and is reached by fewer than `N` steps (again through any graphs). An executable procedure
relative to executable implementations of all supplied functions and decision
instances. The theorem (`barDecide_iff`) proves its exact logical
specification; it does not formalize computability of arbitrary inputs or a
machine encoding. -/
def barDecide (P : Program) (B : List A) (abad : A → Bool) (u : A → Tid → List (Option Val))
    (μ : A → Loc → Val) (f : A → Graph → A) (barB : A → Graph → Bool) (N : ℕ) : Bool :=
  B.all fun b =>
    ((reachC (P.residual (u b) (μ b)) (N + 1)).all fun c =>
        barB b c.abs || !abad (f b c.abs)) &&
    ((reachC (P.residual (u b) (μ b)) N).all fun c =>
        barB b c.abs || (succC (P.residual (u b) (μ b)) c).all fun c' =>
          !barB b c'.abs || decide (f b c'.abs ∈ B))

/-- The configurations of `reachC` are well formed and in `Exec_SC`. -/
theorem reachC_inv {Q : Program} {m : ℕ} {c : Config} (hc : c ∈ reachC Q m) :
    c.Wf ∧ ExecSC Q c.abs := by
  obtain ⟨k, -, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨hW, hE, -⟩ := layerC_inv Q k c hc
  exact ⟨hW, hE⟩

/-- cor:barfinite, decidability: what `barDecide` decides, for every program
(no bound is needed: the property mentions only graphs of size at most
`N + 1`). -/
theorem barDecide_iff (P : Program) (B : List A) (abad : A → Bool)
    (u : A → Tid → List (Option Val)) (μ : A → Loc → Val) (f : A → Graph → A)
    (barB : A → Graph → Bool) (N : ℕ) :
    barDecide P B abad u μ f barB N = true ↔
      ∀ b ∈ B, ∀ H, GReach (P.residual (u b) (μ b)) SC H → H.size ≤ N + 1 →
        (H ∈ boundary (P.residual (u b) (μ b)) {H | barB b H = true} → f b H ∈ B) ∧
        (H ∉ {H | barB b H = true} → f b H ∉ {a | abad a = true}) := by
  unfold barDecide
  rw [List.all_eq_true]
  refine forall₂_congr fun b _ => ?_
  generalize P.residual (u b) (μ b) = Q
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨h2, h1⟩ H hr hsz
    refine ⟨fun hH => ?_, fun hout hab => ?_⟩
    · obtain ⟨hbar, -, H', t, hH', hout', hs⟩ := hH
      have hsz' := hs.size
      obtain ⟨c, hc, rfl⟩ := (mem_reachC_abs Q N H').mpr ⟨hH', by omega⟩
      obtain ⟨c', hc', rfl⟩ := stepC_of_mstep (reachC_inv hc).1 hs
      have h := h1 c hc
      have hnb : barB b c.abs = false := by simpa using hout'
      rw [hnb, Bool.false_or, List.all_eq_true] at h
      have h' := h c' hc'
      have hb' : barB b c'.abs = true := hbar
      rw [hb', Bool.not_true, Bool.false_or] at h'
      exact of_decide_eq_true h'
    · obtain ⟨c, hc, rfl⟩ := (mem_reachC_abs Q (N + 1) H).mpr ⟨hr, hsz⟩
      have h := h2 c hc
      have hnb : barB b c.abs = false := by simpa using hout
      have hab' : abad (f b c.abs) = true := hab
      rw [hnb, hab'] at h
      cases h
  · intro h
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨hr, hsz⟩ := (mem_reachC_abs Q (N + 1) c.abs).mp ⟨c, hc, rfl⟩
      cases hb : barB b c.abs
      · have := (h c.abs hr hsz).2 (by simp [hb])
        have hab : abad (f b c.abs) = false := by simpa using this
        simp [hab]
      · rfl
    · obtain ⟨hr, hsz⟩ := (mem_reachC_abs Q N c.abs).mp ⟨c, hc, rfl⟩
      obtain ⟨hW, hE⟩ := reachC_inv hc
      cases hb : barB b c.abs
      · rw [Bool.false_or, List.all_eq_true]
        intro c' hc'
        obtain ⟨t, hs, -⟩ := mem_succC hW hE hc'
        cases hb' : barB b c'.abs
        · rfl
        · have hsz' := hs.size
          have hbd : c'.abs ∈ boundary Q {H | barB b H = true} :=
            ⟨hb', greach_iff.mpr hs.execSC_right, c.abs, t, hr, by simp [hb], hs⟩
          have := (h c'.abs (greach_iff.mpr hs.execSC_right) (by omega)).1 hbd
          simpa using this
      · rfl

/-- cor:barfinite, "if yes, `P` is safe": with `G_0^b ∉ Bar_b` and depth at
most `N` (hypotheses of the safety half only, as printed), acceptance of
`barDecide` gives safety. -/
theorem Abstraction.safe_of_barDecide {P : Program} (Abs : Abstraction P A)
    {Bad : Set Graph} {abad : A → Bool}
    (hdet : Abs.Determines Bad {a | abad a = true}) {B : List A}
    (hinit : Abs.α (Graph.init P.mem) ∈ B) {barB : A → Graph → Bool} {N : ℕ}
    (h0 : ∀ b ∈ B, barB b (Graph.init (Abs.μ b)) = false)
    (hd : ∀ b ∈ B, DepthLe (Abs.res b) {H | barB b H = true} N)
    (f : A → Graph → A)
    (hf : ∀ G, ExecSC P G → Abs.α G ∈ B → ∀ H, GReach (P.residual G.trace G.memOf) SC H →
      H.size ≤ N + 1 → f (Abs.α G) H = Abs.α (G.comp H))
    (hacc : barDecide P B abad Abs.u Abs.μ f barB N = true) : Safe P SC Bad :=
  Abs.safe_of_bar_obligations (Abad := {a | abad a = true}) (B := {a | a ∈ B})
    (Bar := fun b => {H | barB b H = true}) hdet hinit
    (fun b hb h => by
      have h' : barB b (Graph.init (Abs.μ b)) = true := h
      rw [h0 b hb] at h'
      cases h')
    hd f hf ((barDecide_iff P B abad Abs.u Abs.μ f barB N).mp hacc)

/-! ### `barDecide` and `CheckBar` -/

/-- The verdict of `CheckBar`, for each `b ∈ B`. -/
theorem checkBar_fst_iff (P : Program) (B : List A) (abad : A → Bool)
    (u : A → Tid → List (Option Val)) (μ : A → Loc → Val) (f : A → Graph → A)
    (barB : A → Graph → Bool) (N : ℕ) :
    (CheckBar P B abad u μ f barB N).1 = true ↔
      ∀ b ∈ B, barB b (Graph.init (μ b)) = false ∧
        (visit (P.residual (u b) (μ b)) (barB b) (fun H => !abad (f b H))
          (fun H => decide (f b H ∈ B)) N (Config.init (μ b))).1 = true := by
  unfold CheckBar
  rw [foldAnd_fst]
  simp only [Bool.and_true, List.all_eq_true]
  refine forall₂_congr fun b _ => ?_
  cases h : barB b (Graph.init (μ b)) <;> simp

/-- An accepting traversal at a configuration whose graph is outside the bar,
reached outside the bar, with `size + fuel = N + 1`: the tests outside the bar
and on its boundary up to size `N + 1`, and depth at most `N`, make it accept.
At fuel `0` such a configuration has size `N + 1`, which `DepthLe` excludes. -/
theorem visit_of_obligations {Q : Program} {barB ok3 ok2 : Graph → Bool} {N : ℕ}
    (hd : DepthLe Q {H | barB H = true} N)
    (h3 : ∀ H, GReach Q SC H → H.size ≤ N + 1 → H ∉ {H | barB H = true} → ok3 H = true)
    (h2 : ∀ H, GReach Q SC H → H.size ≤ N + 1 → H ∈ boundary Q {H | barB H = true} →
      ok2 H = true) :
    ∀ (n : ℕ) (c : Config), c.Wf → OutsidePath Q {H | barB H = true} c.abs →
      c.abs.size + n = N + 1 → (visit Q barB ok3 ok2 n c).1 = true := by
  intro n
  induction n with
  | zero =>
    intro c _ hout hsz
    exact absurd (hd c.abs hout.greach (by omega)) hout.not_mem
  | succ n ih =>
    intro c hW hout hsz
    have hr := hout.greach
    have hE : ExecSC Q c.abs := greach_iff.mp hr
    unfold visit
    rw [foldAnd_fst, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun c' hc' => ?_, h3 c.abs hr (by omega) hout.not_mem⟩
    obtain ⟨t, hs, hW'⟩ := mem_succC hW hE hc'
    have hsz' := hs.size
    have hr' : GReach Q SC c'.abs := greach_iff.mpr hs.execSC_right
    cases hb : barB c'.abs
    · simp only [Bool.false_eq_true, ite_false]
      exact ih c' hW' (.step hout hs (by simp [hb])) (by omega)
    · simp only [ite_true]
      exact h2 c'.abs hr' (by omega) ⟨hb, hr', c.abs, t, hr, hout.not_mem, hs⟩

/-- Under `G_0^b ∉ Bar_b` (`h0`) and depth at most `N` (`hd`), acceptance of
the printed test gives acceptance of `CheckBar`; extension closure is not
needed. Without `h0` or `hd` this can fail. -/
theorem checkBar_of_barDecide (P : Program) (B : List A) (abad : A → Bool)
    (u : A → Tid → List (Option Val)) (μ : A → Loc → Val) (f : A → Graph → A)
    (barB : A → Graph → Bool) (N : ℕ)
    (hd : ∀ b ∈ B, DepthLe (P.residual (u b) (μ b)) {H | barB b H = true} N)
    (h0 : ∀ b ∈ B, barB b (Graph.init (μ b)) = false)
    (hacc : barDecide P B abad u μ f barB N = true) :
    (CheckBar P B abad u μ f barB N).1 = true := by
  have hobl := (barDecide_iff P B abad u μ f barB N).mp hacc
  refine (checkBar_fst_iff P B abad u μ f barB N).mpr fun b hb => ⟨h0 b hb, ?_⟩
  refine visit_of_obligations (hd b hb) (fun H hr hsz hout => ?_)
    (fun H hr hsz hbd => ?_) N (Config.init (μ b)) (Config.init_wf _) ?_ ?_
  · have := (hobl b hb H hr hsz).2 hout
    simpa using this
  · exact decide_eq_true ((hobl b hb H hr hsz).1 hbd)
  · rw [Config.init_abs]
    refine .init fun h => ?_
    have h' : barB b (Graph.init (μ b)) = true := h
    rw [h0 b hb] at h'
    cases h'
  · rw [Config.init_abs]
    simp [Graph.size, Graph.init]
    omega

/-- For bars closed under extension and of depth at most `N`, `CheckBar`
accepts iff `G_0^b ∉ Bar_b` for every `b ∈ B` and the printed test accepts.
The direction from `CheckBar` uses extension closure (`hX`) and not `hd`; the
other direction is `checkBar_of_barDecide` and uses `hd` and not `hX`. -/
theorem checkBar_iff_barDecide (P : Program) (B : List A) (abad : A → Bool)
    (u : A → Tid → List (Option Val)) (μ : A → Loc → Val) (f : A → Graph → A)
    (barB : A → Graph → Bool) (N : ℕ)
    (hX : ∀ b ∈ B, BarExtClosed (P.residual (u b) (μ b)) {H | barB b H = true})
    (hd : ∀ b ∈ B, DepthLe (P.residual (u b) (μ b)) {H | barB b H = true} N) :
    (CheckBar P B abad u μ f barB N).1 = true ↔
      (∀ b ∈ B, barB b (Graph.init (μ b)) = false) ∧ barDecide P B abad u μ f barB N = true := by
  refine ⟨fun h => ?_, fun h => checkBar_of_barDecide P B abad u μ f barB N hd h.1 h.2⟩
  have hc := (checkBar_fst_iff P B abad u μ f barB N).mp h
  refine ⟨fun b hb => (hc b hb).1, (barDecide_iff P B abad u μ f barB N).mpr
    fun b hb H hr _ => ?_⟩
  obtain ⟨-, hv⟩ := hc b hb
  have hspec := visit_spec _ _ _ _ N _ hv (Config.init_wf _)
    (by rw [Config.init_abs]; exact execSC_init (P.residual (u b) (μ b)))
  rw [Config.init_abs] at hspec
  refine ⟨fun hbd => ?_, fun hout => ?_⟩
  · obtain ⟨hbar, -, H', t, hH', hout', hs⟩ := hbd
    obtain ⟨-, -, h2⟩ := hspec H' (outsidePath_of_extClosed (hX b hb) hH' hout').outFrom
    exact of_decide_eq_true (h2 t H hs hbar).1
  · obtain ⟨h3, -, -⟩ := hspec H (outsidePath_of_extClosed (hX b hb) hr hout).outFrom
    simpa using h3

end

/-! ### Runs -/

namespace Examples

set_option linter.hashCommand false

-- cor:finite on `P^rw` (MonoExample, ex:mono-enum): `finiteCheck` accepts the
-- list `BM` with `K = 2` ...
#guard finiteCheck Mono.rw Mono.BM Mono.abadM Mono.uM Mono.μM Mono.fM 2
-- ... and rejects the list without `(1,1,0)` (as `mono_reject_wrong` for `Check`).
#guard !finiteCheck Mono.rw [(0, false, false), (1, false, false)] Mono.abadM Mono.uM Mono.μM
  Mono.fM 2

-- cor:barfinite on `P^tg` (ToggleExample, ex:toggle): the printed test accepts
-- `BA` with the cut bars `barB` and `N = 2` ...
#guard barDecide Toggle.tg Toggle.BA Toggle.abadA Toggle.uA Toggle.μA Toggle.fA Toggle.barB 2
-- ... and rejects the list without `(1,1)` (as `toggle_reject` for `CheckBar`).
#guard !barDecide Toggle.tg [(0, 0)] Toggle.abadA Toggle.uA Toggle.μA Toggle.fA Toggle.barB 2

end Examples

end Trust
