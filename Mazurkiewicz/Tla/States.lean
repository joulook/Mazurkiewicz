import Mazurkiewicz.Tla.Insert

/-!
# Reachable states

`tla-popl`, Section 6: raw steps and reachable states (Definition 6.1), the
stuttering proposition (Proposition 6.2), states are final states of prefixes
(Theorem 6.3), and invariants and deadlocks (Corollary 6.4).
-/

noncomputable section

namespace Tla

variable {C V T : Type*}

open Relation

namespace System

variable (M : System C V T)

/-! ### Definition 6.1 -/

/-- A raw step: some evaluation is defined, and its writes are applied. The
state may stay unchanged. -/
def RawStep (s s' : State C V) : Prop := ∃ τ f, M.ev τ s = some f ∧ s' = upd s f.wr

/-- A step by some action. -/
def StepRel (s s' : State C V) : Prop := ∃ a, M.Step s a s'

/-- The states reachable from an initial state by raw steps. -/
def ReachRaw : Set (State C V) := {s | ∃ s₀ ∈ M.init, ReflTransGen M.RawStep s₀ s}

/-- The states reachable from an initial state by steps. -/
def Reach : Set (State C V) := {s | ∃ s₀ ∈ M.init, ReflTransGen M.StepRel s₀ s}

/-- No token is eligible. -/
def Terminal (s : State C V) : Prop := ∀ τ, M.Refused τ s

/-- No evaluation is defined. -/
def Deadlock (s : State C V) : Prop := ∀ τ, M.ev τ s = none

variable {M}

/-- A deadlock is terminal. -/
theorem Deadlock.terminal {s : State C V} (h : M.Deadlock s) : M.Terminal s := by
  rintro τ ⟨a, rfl, ha⟩
  have := ha.1
  rw [h a.tok] at this
  cases this

/-! ### Proposition 6.2 -/

theorem StepRel.rawStep {s s' : State C V} (h : M.StepRel s s') : M.RawStep s s' := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a.tok, a.fp, ha.1, rfl⟩

/-- A raw step is a step or leaves the state unchanged. -/
theorem RawStep.stepRel_or_eq {s s' : State C V} (h : M.RawStep s s') :
    M.StepRel s s' ∨ s' = s := by
  obtain ⟨τ, f, hf, rfl⟩ := h
  by_cases hag : Agrees f.wr s
  · exact Or.inr (agrees_iff_upd_eq.mp hag)
  · exact Or.inl ⟨⟨τ, f.rd, f.wr⟩, ⟨hf, hag⟩, rfl⟩

/-- Proposition 6.2 (stuttering): raw steps and steps reach the same states. -/
theorem reachRaw_eq_reach : M.ReachRaw = M.Reach := by
  ext s
  constructor
  · rintro ⟨s₀, hs₀, h⟩
    refine ⟨s₀, hs₀, ?_⟩
    induction h with
    | refl => exact ReflTransGen.refl
    | tail _ hstep ih =>
      rcases hstep.stepRel_or_eq with h' | h'
      · exact ReflTransGen.tail ih h'
      · rw [h']
        exact ih
  · rintro ⟨s₀, hs₀, h⟩
    exact ⟨s₀, hs₀, ReflTransGen.mono (fun _ _ h' => StepRel.rawStep h') s₀ s h⟩

/-! ### Runs and reachability -/

theorem reflTransGen_stepRel_iff {s₀ s : State C V} :
    ReflTransGen M.StepRel s₀ s ↔ ∃ σ, M.IsRun s₀ σ ∧ after s₀ σ = s := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨[], trivial, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨σ, hσ, rfl⟩ := ih
      obtain ⟨a, ha, rfl⟩ := hstep
      refine ⟨σ ++ [a], ?_, ?_⟩
      · rw [isRun_append]
        exact ⟨hσ, ha, trivial⟩
      · rw [after_append]
        rfl
  · rintro ⟨σ, hσ, rfl⟩
    induction σ generalizing s₀ with
    | nil => exact ReflTransGen.refl
    | cons a σ ih =>
      obtain ⟨ha, hσ'⟩ := isRun_cons.mp hσ
      exact ReflTransGen.head ⟨a, ha, rfl⟩ (ih hσ')

theorem mem_reach_iff {s : State C V} :
    s ∈ M.Reach ↔ ∃ s₀ ∈ M.init, ∃ σ, M.IsRun s₀ σ ∧ after s₀ σ = s := by
  constructor
  · rintro ⟨s₀, hs₀, h⟩
    exact ⟨s₀, hs₀, reflTransGen_stepRel_iff.mp h⟩
  · rintro ⟨s₀, hs₀, h⟩
    exact ⟨s₀, hs₀, reflTransGen_stepRel_iff.mpr h⟩

/-- In a system bounded by `n`, every run from an initial state is an initial
part of a maximal run. -/
theorem BoundedBy.exists_maximal {n : ℕ} (hb : M.BoundedBy n) {s : State C V}
    (hs : s ∈ M.init) :
    ∀ (k : ℕ) (σ : List (Action C V T)), M.IsRun s σ → n - σ.length ≤ k →
      ∃ σ', M.IsMaximal s (σ ++ σ') := by
  intro k
  induction k with
  | zero =>
    intro σ hσ hk
    refine ⟨[], ?_⟩
    rw [List.append_nil]
    refine ⟨hσ, fun τ => ?_⟩
    rintro ⟨a, -, ha⟩
    have hrun : M.IsRun s (σ ++ [a]) := isRun_append.mpr ⟨hσ, ha, trivial⟩
    have := hb s hs _ hrun
    rw [List.length_append, List.length_singleton] at this
    omega
  | succ k ih =>
    intro σ hσ hk
    by_cases hmax : ∀ τ, M.Refused τ (after s σ)
    · exact ⟨[], by rw [List.append_nil]; exact ⟨hσ, hmax⟩⟩
    · obtain ⟨τ, hτ⟩ := not_forall.mp hmax
      obtain ⟨a, -, ha⟩ := not_not.mp hτ
      have hrun : M.IsRun s (σ ++ [a]) := isRun_append.mpr ⟨hσ, ha, trivial⟩
      have hlen : n - (σ ++ [a]).length ≤ k := by
        rw [List.length_append, List.length_singleton]
        omega
      obtain ⟨σ', hσ'⟩ := ih (σ ++ [a]) hrun hlen
      refine ⟨a :: σ', ?_⟩
      rw [List.append_assoc] at hσ'
      exact hσ'

/-! ### Theorem 6.3 -/

/-- Theorem 6.3, first claim: the reachable states are the final states of the
consistent graphs with an initial state of the system. -/
theorem mem_reach_iff_final {s : State C V} :
    s ∈ M.Reach ↔ ∃ G : Graph C V T, G.Valid M ∧ G.s0 ∈ M.init ∧ G.final = s := by
  rw [mem_reach_iff]
  constructor
  · rintro ⟨s₀, hs₀, σ, hσ, rfl⟩
    exact ⟨gr s₀ σ, gr_valid hσ, by rw [gr_s0]; exact hs₀, gr_final s₀ σ⟩
  · rintro ⟨G, hG, hs₀, rfl⟩
    obtain ⟨σ, hσ, hgr⟩ := hG.wf.cons_iff_run.mp hG.cons
    refine ⟨G.s0, hs₀, σ, hσ, ?_⟩
    rw [← gr_final, hgr]

/-- Theorem 6.3, second claim: in a bounded system, the reachable states are
the final states of the prefixes of the graphs of the semantics. -/
theorem mem_reach_iff_prefix (hb : M.Bounded) {s : State C V} :
    s ∈ M.Reach ↔ ∃ G ∈ M.sem, ∃ D, G.IsDown D ∧ (G.restrict D).final = s := by
  constructor
  · intro h
    obtain ⟨s₀, hs₀, σ, hσ, rfl⟩ := mem_reach_iff.mp h
    obtain ⟨n, hn⟩ := hb
    obtain ⟨σ', hmax⟩ := hn.exists_maximal hs₀ (n - σ.length) σ hσ le_rfl
    have hC : (gr s₀ (σ ++ σ')).Complete M := (Graph.complete_gr_iff hmax.1).mpr hmax
    obtain ⟨D, hD, hgr⟩ := isPrefix_gr_append hmax.1
    refine ⟨gr s₀ (σ ++ σ'), ⟨hC, by rw [gr_s0]; exact hs₀⟩, D, hD, ?_⟩
    rw [← hgr, gr_final]
  · rintro ⟨G, ⟨hC, hs₀⟩, D, hD, rfl⟩
    exact mem_reach_iff_final.mpr ⟨G.restrict D, hC.1.restrict hD, hs₀, rfl⟩

/-! ### Corollary 6.4 -/

/-- Corollary 6.4 (1): in a bounded system, a set of states contains all
reachable states iff it contains the final state of every prefix of every
graph of the semantics. -/
theorem reachRaw_subset_iff (hb : M.Bounded) (φ : Set (State C V)) :
    M.ReachRaw ⊆ φ ↔ ∀ G ∈ M.sem, ∀ D, G.IsDown D → (G.restrict D).final ∈ φ := by
  rw [reachRaw_eq_reach]
  constructor
  · intro h G hG D hD
    exact h ((mem_reach_iff_prefix hb).mpr ⟨G, hG, D, hD, rfl⟩)
  · intro h s hs
    obtain ⟨G, hG, D, hD, rfl⟩ := (mem_reach_iff_prefix hb).mp hs
    exact h G hG D hD

/-- Corollary 6.4 (2): the reachable terminal states are the final states of
the graphs of the semantics. Boundedness is not needed. -/
theorem terminal_iff_final {s : State C V} :
    (s ∈ M.Reach ∧ M.Terminal s) ↔ ∃ G ∈ M.sem, G.final = s := by
  constructor
  · rintro ⟨h, ht⟩
    obtain ⟨G, hG, hs₀, rfl⟩ := mem_reach_iff_final.mp h
    exact ⟨G, ⟨⟨hG, ht⟩, hs₀⟩, rfl⟩
  · rintro ⟨G, ⟨hC, hs₀⟩, rfl⟩
    exact ⟨mem_reach_iff_final.mpr ⟨G, hC.1, hs₀, rfl⟩, hC.2⟩

/-- Corollary 6.4 (2): the reachable deadlocks are the final states of the
graphs of the semantics at which no evaluation is defined. -/
theorem deadlock_iff_final {s : State C V} :
    (s ∈ M.ReachRaw ∧ M.Deadlock s) ↔ ∃ G ∈ M.sem, G.final = s ∧ M.Deadlock G.final := by
  rw [reachRaw_eq_reach]
  constructor
  · rintro ⟨h, hd⟩
    obtain ⟨G, hG, rfl⟩ := terminal_iff_final.mp ⟨h, hd.terminal⟩
    exact ⟨G, hG, rfl, hd⟩
  · rintro ⟨G, hG, rfl, hd⟩
    exact ⟨(terminal_iff_final.mpr ⟨G, hG, rfl⟩).1, hd⟩

end System

end Tla
