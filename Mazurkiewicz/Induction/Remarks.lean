import Mazurkiewicz.Induction.Decide.Reach
import Mazurkiewicz.Induction.CutBar

/-!
# Small remarks: `h` as an abstraction, `1`-inductive sets, `F_max`, what `h` forgets

`induction-popl`, for plain programs under SC:

* ex:abstractions (`bridge.tex`, sec:abstraction): `h` is a compositional
  abstraction (`Abstraction.hAbs`, `Abstraction.hAbs_compositional`), and the
  kernel of every abstraction lies inside the kernel of `h`
  (`Abstraction.conf_eq_of_α_eq`). The identity part is
  `Abstraction.identity`, `Abstraction.identity_compositional`
  (`Induction/KInductive.lean`).
* rem:k1 (`bridge.tex`, after thm:ksound): for `K = 1`, (K3) says that no
  realised value of `B` is in `Abad` (`Abstraction.not_mem_of_kinductive_one`);
  a `1`-inductive set gives a one-state certificate of safety
  (`Abstraction.certOfKInd1`, `Abstraction.certOfKInd1_safety`); for `K > 1`
  the set `α⁻¹(B)` need not be closed under single steps
  (`kinductive_two_not_step_closed`).
* rem:readings (ii) (`concepts.tex`, sec:certificates): `F_max` (`stepFmax`),
  its iterates (`stepFmax_iterate`), `lfp F_max = Reachmax(P) = Reach_SC(P)`
  (`mreach_eq_lfp`, `greach_eq_lfp_max`), `F_max(⋃ γ(q)) ⊆ ⋃ γ(q)` for a
  certificate (`Certificate.stepFmax_subset`), and the inclusion of
  thm:soundness by Park induction (`Certificate.greach_subset_park`).
* rem:forgets (`concepts.tex`, sec:sc), the general part: graphs with the same
  configuration have the same futures up to `h` (`conf_eq_futures`); "`Bad` can
  be checked on configurations" (`ConfDetermined`), its characterisation as a
  union of classes of the kernel of `h` on the reachable graphs
  (`confDetermined_iff`), and the reduction of safety to configuration
  reachability (`safe_iff_opReach`).

How the text is read here, and where the Lean statements are weaker or more
restricted than the paper's.

* ex:abstractions: Lean's `Abstraction` has no `conf` field; `conf b` is given
  by representatives `u b t` and a memory `μ b`. For `h` the representatives
  are chosen by `Quotient.out` (noncomputable). "`conf` is the identity" holds
  on the configurations of executions only (`Abstraction.confAbs_eq`); it is
  not stated as `confAbs = id`. The first kernel inclusion
  (`G₁ = G₂ → α G₁ = α G₂`) is congruence and is not stated; the second is
  stated for graphs in `Exec_SC(P)` (`α` is total on graphs in Lean).
* rem:k1: `γ(q) = α⁻¹(B) ∩ Exec_SC(P)` (`α` is total in Lean); the hypothesis
  "`C_P` finite" is vacuous (no choice symbols). The claim for `K > 1` is an
  existential, shown with an example of ours that is not in the paper: the
  program `rd` (one thread reading location `0` forever) and the parity of the
  number of events (`parAbs`); `{0}` is `2`-inductive, but one step from the
  initial graph leaves it.
* rem:readings (ii): the paper's parenthesis (a graph with an outgoing maximal
  step is in `Exec_SC(P)`) is built into `MStep` (`MStep.execSC_left`). The
  paper's certificates have a finite set of states; `Certificate` allows any
  type of states, so the statements generalise the paper's. Park induction is
  `OrderHom.lfp_le`. Part (i) of rem:readings (the tree automaton) is in
  `Induction/Readings.lean`; part (iii) is not formalised.
* rem:forgets: the paper's sentence in (c) is an "only if", a necessary
  condition; here that condition is taken as the definition of "can be checked
  on configurations". `ConfDetermined` is extensional representability of
  `Bad` on the reachable graphs by a set of configurations, not decidability; the two facts that make it the right
  definition are `confDetermined_iff` and `safe_iff_opReach`.
  `conf_eq_futures` is the one-step transfer (finite futures follow by
  induction, not stated); it asks `Exec_SC` of the second graph only (the first is in
  `Exec_SC(P)` by its maximal step). (a) and the property of ex:rw-history
  for which no such set exists are about `P^rw` and belong to the example file
  of `P^rw`; (d) (summaries are not so restricted) is prose and not stated.
-/

namespace Trust

open Program

variable {P : Program} {A : Type}

/-! ### ex:abstractions -/

/-- `h` as an abstraction: `α = conf P`, representatives chosen by `Quotient.out`
(ex:abstractions). -/
noncomputable def Abstraction.hAbs (P : Program) : Abstraction P (Conf P) where
  α := conf P
  u := fun c t => Quotient.out (c.1 t)
  μ := fun c => c.2
  hconf := fun G _ => ⟨fun t _ => by
    have h : St.mk (P.step t) (Quotient.out ((conf P G).1 t)) = St.mk (P.step t) (G.trace t) :=
      Quotient.out_eq _
    exact St.mk_eq_mk.mp h, rfl⟩

/-- `h` is a compositional abstraction (ex:abstractions): `h(G ⊙ H)` depends
only on `h(G)` and `H` (cor:compose (1)). -/
theorem Abstraction.hAbs_compositional (P : Program) : (Abstraction.hAbs P).Compositional := by
  intro G₁ G₂ hG₁ hG₂ h H hH
  have h' : conf P G₁ = conf P G₂ := h
  obtain ⟨htr, hmem⟩ := (conf_eq_iff (P := P)).mp h'
  have hres : P.residual G₁.trace G₁.memOf = P.residual G₂.trace G₂.memOf := by
    rw [hmem]
    exact Program.residual_eq_iff.mpr (fun t _ => htr t)
  have hH₂ : GReach (P.residual G₂.trace G₂.memOf) SC H := hres ▸ hH
  change conf P (G₁.comp H) = conf P (G₂.comp H)
  rw [(greach_comp hG₁ hH).2.2, (greach_comp hG₂ hH₂).2.2, h']

/-- ex:abstractions: the kernel of every abstraction lies inside the kernel of
`h`, on `Exec_SC(P)`. -/
theorem Abstraction.conf_eq_of_α_eq (Abs : Abstraction P A) {G₁ G₂ : Graph}
    (hG₁ : ExecSC P G₁) (hG₂ : ExecSC P G₂) (h : Abs.α G₁ = Abs.α G₂) :
    conf P G₁ = conf P G₂ := by
  rw [← Abs.confAbs_eq hG₁, ← Abs.confAbs_eq hG₂, h]

/-! ### rem:k1 -/

/-- rem:k1: for `K = 1`, (K3) says that no realised value of `B` is in `Abad`. -/
theorem Abstraction.not_mem_of_kinductive_one (Abs : Abstraction P A) {Abad B : Set A}
    (hB : Abs.KInductive Abad B 1) {b : A} (hb : b ∈ B) (hr : Abs.Realised b) : b ∉ Abad := by
  obtain ⟨G, hG, rfl⟩ := hr
  have h := (hB.2 G hG hb (Graph.init G.memOf) Relation.ReflTransGen.refl).2
    (by simp [Graph.size, Graph.init])
  rwa [Graph.comp_init hG.1] at h

/-- rem:k1: the one-state certificate `({q}, q, δ ≡ q, γ(q) = α⁻¹(B) ∩ Exec_SC(P))`
of a `1`-inductive set `B`. (C2) is (K2) for one maximal step. -/
noncomputable def Abstraction.certOfKInd1 (Abs : Abstraction P A) {Abad B : Set A}
    (hB : Abs.KInductive Abad B 1) : Certificate P Unit where
  q₀ := ()
  δ := fun _ _ => some ()
  γ := fun _ => {G | ExecSC P G ∧ Abs.α G ∈ B}
  init := ⟨⟨Graph.init_wf _, exec_init P, SC.cons_init _⟩, hB.1⟩
  cons := by
    rintro - t G ⟨hG, hα⟩ G' hs
    have hs' := apT_eq_some_iff.mp hs
    refine ⟨(), rfl, hs'.execSC_right, ?_⟩
    obtain ⟨H, hH, hsz, rfl⟩ := msteps_decomp hG (τ := [t]) ⟨G, rfl, hs'⟩
    exact (hB.2 G hG hα H hH).1 hsz

/-- rem:k1: the certificate of a `1`-inductive set is a certificate of safety
(C3) for a property that is `α`-determined. -/
theorem Abstraction.certOfKInd1_safety (Abs : Abstraction P A) {Bad : Set Graph} {Abad B : Set A}
    (hdet : Abs.Determines Bad Abad) (hB : Abs.KInductive Abad B 1) :
    (Abs.certOfKInd1 hB).IsSafetyFor Bad := by
  intro q
  refine Set.disjoint_left.mpr ?_
  rintro G ⟨hG, hα⟩ hbad
  exact Abs.not_mem_of_kinductive_one hB hα ⟨G, hG, rfl⟩ ((hdet G hG).mp hbad)

/-- A program with one thread that reads location `0` forever. -/
def rd : Program where
  threads := [0]
  threads_nodup := by decide
  step := fun t _ => if t = 0 then some (.read 0) else none
  mem := fun _ => 0
  step_none := by intro t ht; simp at ht; simp [ht]

/-- `rd` performs no write: the memory of its executions is the initial one. -/
theorem rd_memOf {G : Graph} (hG : ExecSC rd G) : G.memOf = rd.mem := by
  have hm := mreach_iff.mpr (greach_iff.mpr hG)
  clear hG
  induction hm with
  | refl => rfl
  | tail _ hs ih =>
    obtain ⟨t, hs⟩ := hs
    obtain ⟨a, ht, ha, -⟩ := hs.new_event
    have ht0 : t = 0 := by simpa [rd] using ht
    subst ht0
    have ha' : some (Act.read 0) = some a := ha
    obtain rfl := Option.some.inj ha'
    rw [hs.memOf ha]
    exact ih

/-- The parity of the number of events, an abstraction of `rd`. -/
noncomputable def parAbs : Abstraction rd ℕ where
  α := fun G => G.events.card % 2
  u := fun _ _ => []
  μ := fun _ => rd.mem
  hconf := fun _ hG => ⟨fun _ _ _ => rfl, (rd_memOf hG).symm⟩

/-- The number of events of `G ⊙ H`. -/
theorem Graph.comp_events_card {G H : Graph} (hG : G.Wf) :
    (G.comp H).events.card = G.events.card + H.events.card := by
  change (G.events ∪ H.events.image G.emb).card = _
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (Graph.emb_injective G)]
  rw [Finset.disjoint_left]
  intro q hq hq'
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hq'
  exact Graph.emb_not_mem hG r hq

/-- rem:k1, `K > 1`: a `2`-inductive set whose preimage is not closed under
single steps. -/
theorem kinductive_two_not_step_closed :
    parAbs.KInductive ∅ {0} 2 ∧
      ∃ G G', ExecSC rd G ∧ parAbs.α G ∈ ({0} : Set ℕ) ∧ MStep rd 0 G G' ∧
        parAbs.α G' ∉ ({0} : Set ℕ) := by
  have h0 : ExecSC rd (Graph.init rd.mem) := ⟨Graph.init_wf _, exec_init rd, SC.cons_init _⟩
  have hα0 : parAbs.α (Graph.init rd.mem) ∈ ({0} : Set ℕ) := by
    rw [Set.mem_singleton_iff]
    change (Graph.init rd.mem).events.card % 2 = 0
    simp [Graph.init]
  refine ⟨⟨hα0, fun G hG hα H _ => ⟨fun hsz => ?_, fun _ => Set.notMem_empty _⟩⟩, ?_⟩
  · rw [Set.mem_singleton_iff] at hα ⊢
    have hα' : G.events.card % 2 = 0 := hα
    change (G.comp H).events.card % 2 = 0
    rw [Graph.comp_events_card hG.1]
    have : H.events.card = 2 := by
      unfold Graph.size at hsz
      omega
    omega
  · have ht : (0 : Tid) ∈ rd.threads := by simp [rd]
    obtain ⟨G', hs, hev⟩ := exists_mstep h0 ht (a := .read 0) rfl
    refine ⟨_, G', h0, hα0, hs, ?_⟩
    rw [Set.mem_singleton_iff]
    change ¬ (G'.events.card % 2 = 0)
    rw [hev]
    simp [Graph.init]

/-! ### rem:readings (ii) -/

/-- `F_max(X) = {G_init} ∪ {G' | ∃ G ∈ X, t. G →ᵗ G'}` (rem:readings (ii)). -/
def stepFmax (P : Program) (X : Set Graph) : Set Graph :=
  {Graph.init P.mem} ∪ {G' | ∃ G ∈ X, ∃ t, MStep P t G G'}

theorem stepFmax_mono (P : Program) : Monotone (stepFmax P) := by
  intro X Y hXY G hG
  rcases hG with h | ⟨G₀, hG₀, hs⟩
  · exact Or.inl h
  · exact Or.inr ⟨G₀, hXY hG₀, hs⟩

/-- `F_maxⁿ(∅)` is the set of reachable graphs of size at most `n` (as
prop:lfp for `F`). -/
theorem stepFmax_iterate (P : Program) (n : ℕ) :
    (stepFmax P)^[n] ∅ = {G | GReach P SC G ∧ G.size ≤ n} := by
  induction n with
  | zero =>
    ext G
    simp [Graph.size]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext G
    constructor
    · rintro (h | ⟨G₀, ⟨hr, hsz⟩, t, hs⟩)
      · rw [Set.mem_singleton_iff] at h
        subst h
        exact ⟨Relation.ReflTransGen.refl, by simp [Graph.size, Graph.init]⟩
      · exact ⟨hr.tail hs.gstep, by rw [hs.gstep.size]; exact Nat.succ_le_succ hsz⟩
    · rintro ⟨hr, hsz⟩
      rcases Relation.ReflTransGen.cases_tail (mreach_iff.mpr hr) with h | ⟨G₀, hr₀, t, hs⟩
      · exact Or.inl h
      · refine Or.inr ⟨G₀, ⟨mreach_iff.mp hr₀, ?_⟩, t, hs⟩
        have := hs.gstep.size
        omega

/-- rem:readings (ii): `lfp F_max = Reachmax(P)`. -/
theorem mreach_eq_lfp (P : Program) :
    {G | MReach P G} = OrderHom.lfp ⟨stepFmax P, stepFmax_mono P⟩ := by
  apply le_antisymm
  · intro G hG
    induction hG with
    | refl =>
      rw [← OrderHom.map_lfp]
      exact Or.inl rfl
    | tail _ hs ih =>
      obtain ⟨t, hs⟩ := hs
      rw [← OrderHom.map_lfp]
      exact Or.inr ⟨_, ih, t, hs⟩
  · apply OrderHom.lfp_le
    rintro G (h | ⟨G₀, hr, t, hs⟩)
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail hr ⟨t, hs⟩

/-- rem:readings (ii): `lfp F_max = Reach_SC(P)` (with prop:reachmax). -/
theorem greach_eq_lfp_max (P : Program) :
    {G | GReach P SC G} = OrderHom.lfp ⟨stepFmax P, stepFmax_mono P⟩ := by
  rw [← mreach_eq_lfp]
  ext G
  exact mreach_iff.symm

/-- rem:readings (ii): by (C1) and (C2), `⋃ γ(q)` is a pre-fixed point of
`F_max`. -/
theorem Certificate.stepFmax_subset {Q : Type} (C : Certificate P Q) :
    stepFmax P (⋃ q, C.γ q) ⊆ ⋃ q, C.γ q := by
  rintro G' (h | ⟨G, hG, t, hs⟩)
  · rw [Set.mem_singleton_iff] at h
    subst h
    exact Set.mem_iUnion.mpr ⟨C.q₀, C.init⟩
  · obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hG
    obtain ⟨q', -, hq'⟩ := C.cons q t G hq G' (apT_eq_some_iff.mpr hs)
    exact Set.mem_iUnion.mpr ⟨q', hq'⟩

/-- rem:readings (ii): the inclusion of thm:soundness is Park induction for
`F_max`. -/
theorem Certificate.greach_subset_park {Q : Type} (C : Certificate P Q) :
    {G | GReach P SC G} ⊆ ⋃ q, C.γ q := by
  rw [greach_eq_lfp_max]
  exact OrderHom.lfp_le _ C.stepFmax_subset

/-! ### rem:forgets, general part -/

/-- rem:forgets (b), by prop:bisim, as a one-step transfer: a maximal step of
`G₁` is matched by a maximal step of a graph `G₂` with the same configuration,
and the configurations after the steps are equal. "The same futures up to `h`"
follows by symmetry and induction on the number of steps; that lifting is not
stated. -/
theorem conf_eq_futures {G₁ G₂ G₁' : Graph} {t : Tid} (hG₂ : ExecSC P G₂)
    (h : conf P G₁ = conf P G₂) (hs : MStep P t G₁ G₁') :
    ∃ G₂', MStep P t G₂ G₂' ∧ conf P G₁' = conf P G₂' := by
  have h1 := hs.opStep
  rw [h] at h1
  obtain ⟨G₂', hs₂, hc⟩ := exists_mstep_of_opStep hG₂ h1
  exact ⟨G₂', hs₂, hc.symm⟩

/-- rem:forgets (c): `Bad` can be checked on configurations: on the reachable
graphs it is the preimage under `h` of a set of configurations. This is
extensional representability, not decidability. -/
def ConfDetermined (P : Program) (Bad : Set Graph) : Prop :=
  ∃ B : Set (Conf P), ∀ G, GReach P SC G → (G ∈ Bad ↔ conf P G ∈ B)

/-- rem:forgets (c): `Bad` is checked on configurations iff, on the reachable
graphs, it is a union of classes of the kernel of `h`. -/
theorem confDetermined_iff (Bad : Set Graph) :
    ConfDetermined P Bad ↔
      ∀ G₁ G₂, GReach P SC G₁ → GReach P SC G₂ → conf P G₁ = conf P G₂ →
        (G₁ ∈ Bad ↔ G₂ ∈ Bad) := by
  constructor
  · rintro ⟨B, hB⟩ G₁ G₂ h₁ h₂ hc
    rw [hB G₁ h₁, hB G₂ h₂, hc]
  · intro h
    refine ⟨conf P '' {G | GReach P SC G ∧ G ∈ Bad},
      fun G hG => ⟨fun hb => ⟨G, ⟨hG, hb⟩, rfl⟩, ?_⟩⟩
    rintro ⟨G', ⟨hG', hb'⟩, hc⟩
    exact (h G' G hG' hG hc).mp hb'

/-- rem:forgets (c): for a property checked on configurations by `B`, safety is
the unreachability of `B` in the interleaving semantics (with cor:op (1)). -/
theorem safe_iff_opReach {Bad : Set Graph} {B : Set (Conf P)}
    (hB : ∀ G, GReach P SC G → (G ∈ Bad ↔ conf P G ∈ B)) :
    Safe P SC Bad ↔ ∀ c, OpReach P c → c ∉ B := by
  constructor
  · intro hsafe c hc hcB
    obtain ⟨G, hG, rfl⟩ := (conf_reach P c).mpr hc
    exact hsafe G hG ((hB G hG).mpr hcB)
  · intro h G hG hbad
    exact h _ ((conf_reach P _).mp ⟨G, hG, rfl⟩) ((hB G hG).mp hbad)

end Trust
