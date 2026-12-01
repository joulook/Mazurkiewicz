import Mazurkiewicz.Tla.LexNF

/-!
# A worked system

The system `S₁` of `tla-popl`, Example 2.5: one cell `x` with natural values,
initially `0`, and two tokens `P : x = 0 ∧ x' = 1` and `Q : x = 0 ∧ x' = 2`.
The token `P` is `true` and `Q` is `false`.

The file shows that the hypotheses of the development hold in a concrete
system: `S₁` is bounded and finitely branching, its maximal runs are the two
one-step runs, its semantics has exactly two graphs, and they are different.
It also computes the first insertion of Example 5.8: inserting `Q` before the
event of `P` removes that event and gives the graph of the run of `Q`.
-/

noncomputable section

namespace Tla

namespace S1

/-- The initial state: `x = 0`. -/
def s0 : State Unit ℕ := fun _ => 0

/-- The footprint of a token at a state with `x = 0`: it reads `0` and writes
`1` (token `P`, `true`) or `2` (token `Q`, `false`). -/
def fp (τ : Bool) : Footprint Unit ℕ := ⟨fun _ => some 0, fun _ => some (if τ then 1 else 2)⟩

/-- The system `S₁`. -/
def M : System Unit ℕ Bool where
  init := {s0}
  ev := fun τ s => if s () = 0 then some (fp τ) else none
  fs1 := by
    intro τ s f h
    by_cases hs : s () = 0
    · simp only [hs, ↓reduceIte, Option.some.injEq] at h
      subst h
      intro c v hv
      have hv' : (0 : ℕ) = v := Option.some.inj hv
      rw [← hv']
      exact hs
    · simp [hs] at h
  fs2 := by
    intro τ s s' f h hag
    by_cases hs : s () = 0
    · simp only [hs, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hs' : s' () = 0 := hag () 0 rfl
      simp [hs']
    · simp [hs] at h

/-- The action of a token at a state with `x = 0`. -/
def act (τ : Bool) : Action Unit ℕ Bool := ⟨τ, (fp τ).rd, (fp τ).wr⟩

theorem ev_of_zero {s : State Unit ℕ} (hs : s () = 0) (τ : Bool) : M.ev τ s = some (fp τ) := by
  change (if s () = 0 then some (fp τ) else none) = some (fp τ)
  simp [hs]

theorem ev_of_ne {s : State Unit ℕ} (hs : s () ≠ 0) (τ : Bool) : M.ev τ s = none := by
  change (if s () = 0 then some (fp τ) else none) = none
  simp [hs]

theorem isAct_act {s : State Unit ℕ} (hs : s () = 0) (τ : Bool) : M.IsAct s (act τ) := by
  refine ⟨ev_of_zero hs τ, fun hag => ?_⟩
  have h : s () = if τ then 1 else 2 := hag () _ rfl
  rw [hs] at h
  cases τ <;> simp at h

theorem isAct_iff {s : State Unit ℕ} {a : Action Unit ℕ Bool} :
    M.IsAct s a ↔ s () = 0 ∧ a = act a.tok := by
  constructor
  · rintro ⟨hev, -⟩
    by_cases hs : s () = 0
    · refine ⟨hs, ?_⟩
      rw [ev_of_zero hs] at hev
      have h' : fp a.tok = a.fp := Option.some.inj hev
      obtain ⟨t, r, w⟩ := a
      have hr : (fp t).rd = r := congrArg Footprint.rd h'
      have hw : (fp t).wr = w := congrArg Footprint.wr h'
      subst hr hw
      rfl
    · rw [ev_of_ne hs] at hev
      cases hev
  · rintro ⟨hs, ha⟩
    rw [ha]
    exact isAct_act hs _

/-- After the action of a token, `x` is not `0`. -/
theorem upd_act_ne (τ : Bool) : upd s0 (act τ).wr () ≠ 0 := by
  cases τ <;> simp [upd, act, fp]

/-- The runs from the initial state: the empty run and the two one-step runs. -/
theorem run_cases {σ : List (Action Unit ℕ Bool)} (h : M.IsRun s0 σ) :
    σ = [] ∨ ∃ τ, σ = [act τ] := by
  cases σ with
  | nil => exact Or.inl rfl
  | cons a σ' =>
    obtain ⟨ha, hσ'⟩ := System.isRun_cons.mp h
    obtain ⟨-, haeq⟩ := isAct_iff.mp ha
    cases σ' with
    | nil => exact Or.inr ⟨a.tok, by rw [← haeq]⟩
    | cons b σ'' =>
      obtain ⟨hb, -⟩ := System.isRun_cons.mp hσ'
      obtain ⟨hs1, -⟩ := isAct_iff.mp hb
      rw [haeq] at hs1
      exact absurd hs1 (upd_act_ne _)

/-- The maximal runs from the initial state are the two one-step runs. -/
theorem maximal_iff {σ : List (Action Unit ℕ Bool)} :
    M.IsMaximal s0 σ ↔ ∃ τ, σ = [act τ] := by
  constructor
  · rintro ⟨hrun, hmax⟩
    rcases run_cases hrun with rfl | h
    · exact absurd ⟨act true, rfl, isAct_act rfl true⟩ (hmax true)
    · exact h
  · rintro ⟨τ, rfl⟩
    refine ⟨⟨isAct_act rfl τ, trivial⟩, fun τ' hel => ?_⟩
    obtain ⟨a, -, ha⟩ := hel
    exact upd_act_ne τ (isAct_iff.mp ha).1

/-- `S₁` is bounded by `1`. -/
theorem boundedBy : M.BoundedBy 1 := by
  intro s hs σ hσ
  have hs' : s = s0 := Set.mem_singleton_iff.mp hs
  subst hs'
  rcases run_cases hσ with rfl | ⟨τ, rfl⟩ <;> simp

theorem bounded : M.Bounded := ⟨1, boundedBy⟩

/-- `S₁` is finitely branching. -/
theorem finBranching : M.FinBranching :=
  ⟨Set.finite_singleton s0, fun _ _ _ _ => Set.toFinite _⟩

/-- The semantics of `S₁` has exactly two graphs: the graphs of the two
one-step runs. -/
theorem mem_sem_iff {G : Graph Unit ℕ Bool} :
    G ∈ M.sem ↔ G = gr s0 [act true] ∨ G = gr s0 [act false] := by
  rw [System.mem_sem_iff_maximal]
  constructor
  · rintro ⟨s, hs, σ, hmax, rfl⟩
    have hs' : s = s0 := Set.mem_singleton_iff.mp hs
    subst hs'
    obtain ⟨τ, rfl⟩ := maximal_iff.mp hmax
    cases τ
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨s0, Set.mem_singleton s0, _, maximal_iff.mpr ⟨true, rfl⟩, rfl⟩
    · exact ⟨s0, Set.mem_singleton s0, _, maximal_iff.mpr ⟨false, rfl⟩, rfl⟩

/-- The two graphs are different. -/
theorem gr_ne : gr s0 [act true] ≠ gr s0 [act false] := by
  intro h
  have h1 : (Graph.initial s0).newEv (act true) ∈ ((Graph.initial s0).app (act true)).E :=
    Graph.mem_app_E.mpr (Or.inl rfl)
  have h2 : (Graph.initial s0).newEv (act true) ∈ ((Graph.initial s0).app (act false)).E := by
    have h' : (Graph.initial s0).app (act true) = (Graph.initial s0).app (act false) := h
    rw [← h']
    exact h1
  rcases Graph.mem_app_E.mp h2 with h3 | h3
  · have h4 := congrArg TEv.tok h3
    simp [act] at h4
  · simp [Graph.initial] at h3

/-- Every graph of the semantics is reached by exactly one run of the
exploration by least linear extensions. -/
example {G : Graph Unit ℕ Bool} (hG : G ∈ M.sem) :
    ∃! σ, TopRun M Graph.lexTop G.s0 σ ∧ gr G.s0 σ = G :=
  lexNF_existsUnique hG.1.1

/-- The reachable states are the final states of the prefixes of the two
graphs. -/
example {s : State Unit ℕ} :
    s ∈ M.Reach ↔ ∃ G ∈ M.sem, ∃ D, G.IsDown D ∧ (G.restrict D).final = s :=
  System.mem_reach_iff_prefix bounded

/-- Example 5.8, first part: in the graph of the run of `P`, inserting the
action of `Q` at the empty prefix removes the event of `P`, and the result is
the graph of the run of `Q`. -/
theorem ins_example :
    (gr s0 [act true]).ins ∅ (act false) ((gr s0 [act true]).kept ∅ (act false)) =
      gr s0 [act false] := by
  classical
  have hE : ∀ x, x ∈ (gr s0 [act true]).E → x = (Graph.initial s0).newEv (act true) := by
    intro x hx
    have hx' : x ∈ ((Graph.initial s0).app (act true)).E := hx
    rcases Graph.mem_app_E.mp hx' with h | h
    · exact h
    · simp [Graph.initial] at h
  have hk : (gr s0 [act true]).kept ∅ (act false) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxE, hall⟩ := Graph.mem_kept.mp hx
    have hw : () ∈ dom x.wr := by
      rw [hE x hxE]
      exact ⟨1, rfl⟩
    have hrem : x ∈ (gr s0 [act true]).removed ∅ (act false) :=
      Graph.mem_removed.mpr ⟨hxE, by simp, Or.inr ⟨(), ⟨2, rfl⟩, Or.inr hw⟩⟩
    exact (hall x hrem).1 rfl
  rw [hk, Graph.ins_self, Graph.restrict_empty]
  rfl

end S1

end Tla
