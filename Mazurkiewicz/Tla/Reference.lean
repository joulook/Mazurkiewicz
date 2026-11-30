import Mazurkiewicz.Tla.Search
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.List.Lex

/-!
# The reference enumeration

`tla-popl`, Section 7.1, Proposition 7.2. In a bounded and finitely branching
system the runs from an initial state are finitely many (`finite_runs`), and
so are the consistent graphs with an initial state of the system
(`finite_valid`). The graphs of the semantics are the graphs of the maximal
runs from initial states (`mem_sem_iff_maximal`), a run is determined by its
word of tokens (`IsRun.eq_of_tok`), and every graph of the semantics is the
graph of exactly one maximal run whose word of tokens is least among the runs
with this graph (`reference_existsUnique`). The order on the words of tokens
is the lexicographic order of a linear order on the tokens.
-/

noncomputable section

namespace Tla

variable {C V T : Type*}

namespace System

variable {M : System C V T}

/-- A run is determined by its word of tokens. -/
theorem IsRun.eq_of_tok {s : State C V} :
    ∀ {σ σ' : List (Action C V T)}, M.IsRun s σ → M.IsRun s σ' →
      σ.map Action.tok = σ'.map Action.tok → σ = σ' := by
  intro σ
  induction σ generalizing s with
  | nil =>
    intro σ' _ _ h
    cases σ' with
    | nil => rfl
    | cons b l => simp at h
  | cons a σ ih =>
    intro σ' h1 h2 h
    cases σ' with
    | nil => simp at h
    | cons b σ' =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      obtain ⟨ha, hσ⟩ := isRun_cons.mp h1
      obtain ⟨hb, hσ'⟩ := isRun_cons.mp h2
      have hab : a = b := ha.unique hb h.1
      subst hab
      rw [ih hσ hσ' h.2]

/-- Finitely many actions at the state after a run from an initial state. -/
theorem finite_acts (hf : M.FinBranching) {s₀ : State C V} (hs : s₀ ∈ M.init)
    {σ : List (Action C V T)} (hσ : M.IsRun s₀ σ) : {a | M.IsAct (after s₀ σ) a}.Finite := by
  apply Set.Finite.of_finite_image (f := Action.tok)
  · refine (hf.2 s₀ hs σ hσ).subset ?_
    rintro τ ⟨a, ha, rfl⟩
    exact ⟨a, rfl, ha⟩
  · intro a ha a' ha' h
    exact IsAct.unique ha ha' h

/-- Finitely many runs of a given length from an initial state. -/
theorem finite_runs_len (hf : M.FinBranching) {s₀ : State C V} (hs : s₀ ∈ M.init) :
    ∀ k : ℕ, {σ : List (Action C V T) | M.IsRun s₀ σ ∧ σ.length = k}.Finite := by
  intro k
  induction k with
  | zero =>
    apply (Set.finite_singleton ([] : List (Action C V T))).subset
    rintro σ ⟨-, h⟩
    exact List.length_eq_zero_iff.mp h
  | succ k ih =>
    have hsub : {σ : List (Action C V T) | M.IsRun s₀ σ ∧ σ.length = k + 1} ⊆
        ⋃ σ ∈ {σ : List (Action C V T) | M.IsRun s₀ σ ∧ σ.length = k},
          (fun a => σ ++ [a]) '' {a | M.IsAct (after s₀ σ) a} := by
      rintro σ' ⟨hrun, hlen⟩
      have hne : σ' ≠ [] := by
        rintro rfl
        simp at hlen
      obtain ⟨σ, a, rfl⟩ : ∃ σ a, σ' = σ ++ [a] :=
        ⟨σ'.dropLast, σ'.getLast hne, (List.dropLast_append_getLast hne).symm⟩
      rw [isRun_append] at hrun
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨σ, ⟨hrun.1, by simpa using hlen⟩, a, (isRun_cons.mp hrun.2).1, rfl⟩
    exact (Set.Finite.biUnion ih fun σ hσ => (finite_acts hf hs hσ.1).image _).subset hsub

/-- Proposition 7.2, first claim: a bounded and finitely branching system has
finitely many runs from an initial state. -/
theorem finite_runs (hb : M.Bounded) (hf : M.FinBranching) {s₀ : State C V} (hs : s₀ ∈ M.init) :
    {σ : List (Action C V T) | M.IsRun s₀ σ}.Finite := by
  obtain ⟨n, hn⟩ := hb
  have hsub : {σ : List (Action C V T) | M.IsRun s₀ σ} ⊆
      ⋃ k ∈ (↑(Finset.range (n + 1)) : Set ℕ),
        {σ : List (Action C V T) | M.IsRun s₀ σ ∧ σ.length = k} := by
    intro σ hσ
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.coe_range, Set.mem_Iio]
    exact ⟨σ.length, Nat.lt_succ_of_le (hn s₀ hs σ hσ), hσ, rfl⟩
  exact (Set.Finite.biUnion (Finset.finite_toSet _) fun k _ => finite_runs_len hf hs k).subset hsub

/-- A bounded and finitely branching system has finitely many consistent
graphs with an initial state of the system. -/
theorem finite_valid (hb : M.Bounded) (hf : M.FinBranching) :
    {G : Graph C V T | G.Valid M ∧ G.s0 ∈ M.init}.Finite := by
  have hsub : {G : Graph C V T | G.Valid M ∧ G.s0 ∈ M.init} ⊆
      ⋃ s₀ ∈ M.init, (gr s₀) '' {σ : List (Action C V T) | M.IsRun s₀ σ} := by
    rintro G ⟨hG, hs⟩
    obtain ⟨σ, hσ, hgr⟩ := hG.wf.cons_iff_run.mp hG.cons
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨G.s0, hs, σ, hσ, hgr⟩
  exact (Set.Finite.biUnion hf.1 fun s₀ hs => (finite_runs hb hf hs).image _).subset hsub

/-- Proposition 7.2, first claim: finitely many runs from the initial states. -/
theorem finite_runs_init (hb : M.Bounded) (hf : M.FinBranching) :
    {p : State C V × List (Action C V T) | p.1 ∈ M.init ∧ M.IsRun p.1 p.2}.Finite := by
  have hsub : {p : State C V × List (Action C V T) | p.1 ∈ M.init ∧ M.IsRun p.1 p.2} ⊆
      ⋃ s₀ ∈ M.init, (Prod.mk s₀) '' {σ : List (Action C V T) | M.IsRun s₀ σ} := by
    rintro ⟨s₀, σ⟩ ⟨hs, hσ⟩
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
    exact ⟨s₀, hs, σ, hσ, rfl⟩
  exact (Set.Finite.biUnion hf.1 fun s₀ hs => (finite_runs hb hf hs).image _).subset hsub

/-- A bounded and finitely branching system has finitely many complete graphs. -/
theorem finite_sem (hb : M.Bounded) (hf : M.FinBranching) : M.sem.Finite :=
  (finite_valid hb hf).subset fun _ hG => ⟨hG.1.1, hG.2⟩

/-- A bounded and finitely branching system has a sound, complete and optimal
enumeration (Definition 7.1): a list without repetition of the graphs of its
semantics. This is existence only, from finiteness; that the reference
sequence of Proposition 7.2 is such a list is `mem_sem_iff_maximal` with
`reference_existsUnique`. -/
theorem exists_enumeration (hb : M.Bounded) (hf : M.FinBranching) :
    ∃ out : List (Graph C V T), out.Nodup ∧ ∀ G, G ∈ out ↔ G ∈ M.sem :=
  ⟨(finite_sem hb hf).toFinset.toList, Finset.nodup_toList _, fun G => by
    rw [Finset.mem_toList, Set.Finite.mem_toFinset]⟩

/-- The graphs of the semantics are the graphs of the maximal runs from the
initial states. -/
theorem mem_sem_iff_maximal {G : Graph C V T} :
    G ∈ M.sem ↔ ∃ s₀ ∈ M.init, ∃ σ, M.IsMaximal s₀ σ ∧ gr s₀ σ = G := by
  constructor
  · rintro ⟨hC, hs⟩
    obtain ⟨σ, hσ, hgr⟩ := hC.1.wf.cons_iff_run.mp hC.1.cons
    refine ⟨G.s0, hs, σ, ?_, hgr⟩
    rw [← Graph.complete_gr_iff hσ, hgr]
    exact hC
  · rintro ⟨s₀, hs, σ, hmax, rfl⟩
    exact ⟨(Graph.complete_gr_iff hmax.1).mpr hmax, by rw [gr_s0]; exact hs⟩

/-- Proposition 7.2: in a bounded and finitely branching system, every graph
of the semantics is the graph of exactly one maximal run from its initial
state whose word of tokens is least among the runs with this graph. So the
graphs of these runs are a sound, complete and optimal enumeration. -/
theorem reference_existsUnique [LinearOrder T] (hb : M.Bounded) (hf : M.FinBranching)
    {G : Graph C V T} (hG : G ∈ M.sem) :
    ∃! σ, M.IsMaximal G.s0 σ ∧ gr G.s0 σ = G ∧
      ∀ σ', M.IsRun G.s0 σ' → gr G.s0 σ' = G → σ.map Action.tok ≤ σ'.map Action.tok := by
  obtain ⟨hC, hs⟩ := hG
  obtain ⟨σ₀, hσ₀, hgr₀⟩ := hC.1.wf.cons_iff_run.mp hC.1.cons
  have hfin : {σ : List (Action C V T) | M.IsRun G.s0 σ ∧ gr G.s0 σ = G}.Finite :=
    (finite_runs hb hf hs).subset fun σ hσ => hσ.1
  obtain ⟨σ, ⟨hσ, hgr⟩, hmin⟩ :=
    Set.exists_min_image _ (fun σ : List (Action C V T) => σ.map Action.tok) hfin ⟨σ₀, hσ₀, hgr₀⟩
  have hmax : M.IsMaximal G.s0 σ := by
    rw [← Graph.complete_gr_iff hσ, hgr]
    exact hC
  refine ⟨σ, ⟨hmax, hgr, fun σ' h1 h2 => hmin σ' ⟨h1, h2⟩⟩, ?_⟩
  rintro σ' ⟨hmax', hgr', hmin'⟩
  exact IsRun.eq_of_tok hmax'.1 hσ (le_antisymm (hmin' σ hσ hgr) (hmin σ' ⟨hmax'.1, hgr'⟩))

end System

end Tla
