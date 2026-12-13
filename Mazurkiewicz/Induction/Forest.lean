import Mazurkiewicz.Induction.FullObl

/-!
# The bounded forest

Safety of a program `P` (bounded or not) stated on the trees of Algorithm 1 for
the truncations `P|κ`, one tree per budget `κ`.

The graph-level facts are in the port and in `Induction/Budgets.lean`: an
execution `G` of `P` is a full execution of `P|cnt(G)`
(`Program.Exec.full_trunc_cnt`). This file adds the configurations: the tree
of `P|κ` is `Reach (P.trunc κ) M`, and a leaf is a configuration without a
step.

* `Reach.trunc_sound`: a node of the tree of `P|κ` carries a consistent
  execution of `P` within the budget.
* `forest_complete`: a consistent execution `G` of `P` is the graph of a leaf
  of the tree of `P|cnt(G)`. No hypothesis on `P`; `M` extensible.
* `safe_iff_forest`, `safe_iff_forest_leaf`, `safe_of_forest_leaf`: `P` is
  safe iff no node (no leaf) of any tree of the forest is bad. `Bad` is an
  arbitrary set of graphs.
* `IsForestInvariant`, `IsForestInvariant.safe`, `Safe.isForestInvariant`,
  `safe_iff_exists_forestInvariant`: the invariant rule on pairs of a budget
  and a configuration.
* `safe_of_forestInvariant_supported`: the rule asked only for the budgets
  that are `0` outside the threads of `P`.
* `forest_cover`: under SC, an execution `G` is a prefix of a node of the tree
  of `P|κ` for every bounded `κ` above `cnt(G)`.
* `safe_iff_forest_cofinal`, `safe_iff_forest_uniform`: under SC and for `Bad`
  closed under extension among the SC executions of `P` (`ExtClosed`), a
  cofinal set of bounded budgets is enough, for example the constant budgets.

The scheduler order is the one of the port (`nextLt`: thread first). It is not
fair, and the tree of an unbounded `P` itself can miss reachable graphs; the
forest does not.
-/

namespace Trust

open Program

variable {P : Program} {M : Model}

/-- A configuration without a step of Algorithm 1. -/
def IsLeaf (P : Program) (M : Model) (c : Config) : Prop := ∀ c', ¬ Step P M c c'

/-- The nodes of the forest: pairs of a budget `κ` and a configuration of the
tree of `P|κ`. -/
def forest (P : Program) (M : Model) : Set ((Tid → ℕ) × Config) :=
  {p | Reach (P.trunc p.1) M p.2}

/-- The invariant rule on the forest: `X` contains the initial configuration
with every budget, is closed under the steps of `P|κ` at budget `κ`, and has
no bad graph. -/
def IsForestInvariant (P : Program) (M : Model) (Bad : Set Graph)
    (X : Set ((Tid → ℕ) × Config)) : Prop :=
  (∀ κ, (κ, Config.init P.mem) ∈ X) ∧
    (∀ κ c c', (κ, c) ∈ X → Step (P.trunc κ) M c c' → (κ, c') ∈ X) ∧
      ∀ κ c, (κ, c) ∈ X → c.abs ∉ Bad

theorem Graph.cnt_le_card (G : Graph) (t : Tid) : G.cnt t ≤ G.events.card :=
  Finset.card_filter_le _ _

/-- A thread that is not listed has no event in an execution. -/
theorem Program.Exec.cnt_of_not_mem {G : Graph} (hG : G.Wf) (hE : P.Exec G) {t : Tid}
    (ht : t ∉ P.threads) : G.cnt t = 0 := by
  by_contra h
  obtain ⟨e, he, het, -⟩ := (hG.exists_idx_iff t 0).mpr (Nat.pos_of_ne_zero h)
  exact ht (het ▸ hE.tid_mem hG he)

/-- A configuration with a full graph is a leaf. -/
theorem isLeaf_of_full {c : Config} (hf : P.Full c.abs) : IsLeaf P M c := by
  rintro c' ⟨e, k, hs⟩
  have h := hs.isNext.1
  unfold Program.Full at hf
  rw [hf] at h
  exact List.not_mem_nil h

/-- A node of the tree of `P|κ` carries a well-formed, consistent execution of
`P` within the budget `κ`. -/
theorem Reach.trunc_sound {κ : Tid → ℕ} {c : Config} (h : Reach (P.trunc κ) M c) :
    c.abs.Wf ∧ P.Exec c.abs ∧ M.cons c.abs ∧ ∀ t, c.abs.cnt t ≤ κ t := by
  obtain ⟨hw, -, hc, hE⟩ := h.sound
  obtain ⟨hE', hle⟩ := (exec_trunc_iff hw.1 κ).mp hE
  exact ⟨hw.1, hE', hc, hle⟩

/-- A well-formed, consistent execution `G` of `P` is the graph of a leaf of
the tree of `P|cnt(G)`, and that budget is `0` outside the threads of `P`. -/
theorem forest_complete (hM : M.Extensible) {G : Graph} (hG : G.Wf) (hE : P.Exec G)
    (hc : M.cons G) :
    (∀ t, t ∉ P.threads → G.cnt t = 0) ∧
      ∃ c, Reach (P.trunc G.cnt) M c ∧ c.abs = G ∧ IsLeaf (P.trunc G.cnt) M c := by
  refine ⟨fun t ht => hE.cnt_of_not_mem hG ht, ?_⟩
  obtain ⟨hE', hF⟩ := Exec.full_trunc_cnt hG hE
  obtain ⟨c, hr, habs⟩ :=
    complete (trunc_bounded (P := P) G.cnt_le_card) hM hG hE' hc hF
  exact ⟨c, hr, habs, isLeaf_of_full (habs ▸ hF)⟩

/-- A safe program has no bad node in any tree of the forest. -/
theorem Safe.reach_trunc {Bad : Set Graph} (hs : Safe P M Bad) {κ : Tid → ℕ} {c : Config}
    (hr : Reach (P.trunc κ) M c) : c.abs ∉ Bad := by
  obtain ⟨hw, hE, hc, -⟩ := hr.trunc_sound
  exact hs _ (greach_iff.mpr ⟨hw, hE, hc⟩)

/-- If no leaf of a tree of the forest is bad, for the budgets that are `0`
outside the threads of `P`, then `P` is safe. -/
theorem safe_of_forest_leaf (hM : M.Extensible) {Bad : Set Graph}
    (h : ∀ κ : Tid → ℕ, (∀ t, t ∉ P.threads → κ t = 0) →
      ∀ c, Reach (P.trunc κ) M c → IsLeaf (P.trunc κ) M c → c.abs ∉ Bad) :
    Safe P M Bad := by
  intro G hG
  obtain ⟨hw, hE, hc⟩ := greach_iff.mp hG
  obtain ⟨h0, c, hr, habs, hl⟩ := forest_complete hM hw hE hc
  exact habs ▸ h _ h0 c hr hl

/-- Safety on the forest: `P` is safe iff no node of any tree is bad. -/
theorem safe_iff_forest (hM : M.Extensible) (Bad : Set Graph) :
    Safe P M Bad ↔ ∀ (κ : Tid → ℕ) (c : Config), Reach (P.trunc κ) M c → c.abs ∉ Bad :=
  ⟨fun hs _ _ hr => hs.reach_trunc hr,
    fun h => safe_of_forest_leaf hM (fun κ _ c hr _ => h κ c hr)⟩

/-- Safety on the forest: `P` is safe iff no leaf of any tree is bad. -/
theorem safe_iff_forest_leaf (hM : M.Extensible) (Bad : Set Graph) :
    Safe P M Bad ↔
      ∀ (κ : Tid → ℕ) (c : Config), Reach (P.trunc κ) M c → IsLeaf (P.trunc κ) M c →
        c.abs ∉ Bad :=
  ⟨fun hs _ _ hr _ => hs.reach_trunc hr,
    fun h => safe_of_forest_leaf hM (fun κ _ c hr hl => h κ c hr hl)⟩

/-- An invariant of the forest contains the forest. -/
theorem IsForestInvariant.forest_subset {Bad : Set Graph} {X : Set ((Tid → ℕ) × Config)}
    (hX : IsForestInvariant P M Bad X) : forest P M ⊆ X := by
  rintro ⟨κ, c⟩ hr
  change Reach (P.trunc κ) M c at hr
  unfold Reach at hr
  induction hr with
  | refl => exact hX.1 κ
  | tail _ hs ih => exact hX.2.1 κ _ _ ih hs

/-- Soundness of the invariant rule on the forest. -/
theorem IsForestInvariant.safe (hM : M.Extensible) {Bad : Set Graph}
    {X : Set ((Tid → ℕ) × Config)} (hX : IsForestInvariant P M Bad X) : Safe P M Bad :=
  (safe_iff_forest hM Bad).mpr (fun κ c hr => hX.2.2 κ c (hX.forest_subset hr))

/-- The forest of a safe program is an invariant. -/
theorem Safe.isForestInvariant {Bad : Set Graph} (hs : Safe P M Bad) :
    IsForestInvariant P M Bad (forest P M) :=
  ⟨fun _ => Relation.ReflTransGen.refl,
    fun _ _ _ hr hst => Relation.ReflTransGen.tail hr hst,
    fun _ _ hr => hs.reach_trunc hr⟩

/-- The invariant rule on the forest is sound and complete. -/
theorem safe_iff_exists_forestInvariant (hM : M.Extensible) (Bad : Set Graph) :
    Safe P M Bad ↔ ∃ X, IsForestInvariant P M Bad X :=
  ⟨fun hs => ⟨_, hs.isForestInvariant⟩, fun ⟨_, hX⟩ => hX.safe hM⟩

/-- The invariant rule on the forest, asked only for the budgets that are `0`
outside the threads of `P`. -/
theorem safe_of_forestInvariant_supported (hM : M.Extensible) {Bad : Set Graph}
    {X : Set ((Tid → ℕ) × Config)}
    (h1 : ∀ κ : Tid → ℕ, (∀ t, t ∉ P.threads → κ t = 0) → (κ, Config.init P.mem) ∈ X)
    (h2 : ∀ (κ : Tid → ℕ) (c c' : Config), (∀ t, t ∉ P.threads → κ t = 0) →
      (κ, c) ∈ X → Step (P.trunc κ) M c c' → (κ, c') ∈ X)
    (h3 : ∀ (κ : Tid → ℕ) (c : Config), (∀ t, t ∉ P.threads → κ t = 0) →
      (κ, c) ∈ X → c.abs ∉ Bad) :
    Safe P M Bad := by
  have key : ∀ κ : Tid → ℕ, (∀ t, t ∉ P.threads → κ t = 0) →
      ∀ c, Reach (P.trunc κ) M c → (κ, c) ∈ X := by
    intro κ h0 c hr
    unfold Reach at hr
    induction hr with
    | refl => exact h1 κ h0
    | tail _ hs ih => exact h2 κ _ _ h0 ih hs
  exact safe_of_forest_leaf hM (fun κ h0 c hr _ => h3 κ c h0 (key κ h0 c hr))

/-- Cover within a budget, under SC: a consistent execution `G` of `P` is a
prefix of the graph of a node of the tree of `P|κ`, for every bounded budget
`κ` above `cnt(G)`. -/
theorem forest_cover {G : Graph} (hG : GReach P SC G) {κ : Tid → ℕ} {n : ℕ}
    (hn : ∀ t, κ t ≤ n) (hle : ∀ t, G.cnt t ≤ κ t) :
    ∃ c, Reach (P.trunc κ) SC c ∧ G.IsPrefixOf c.abs := by
  obtain ⟨hw, hE, hc⟩ := greach_iff.mp hG
  have hb : (P.trunc κ).Bounded n := trunc_bounded hn
  have hG' : GReach (P.trunc κ) SC G :=
    greach_iff.mpr ⟨hw, (exec_trunc_iff hw κ).mpr ⟨hE, hle⟩, hc⟩
  obtain ⟨Gf, hGf, hfull, hpre⟩ := exists_full_extension hb hG'
  obtain ⟨hwf, hEf, hcf⟩ := greach_iff.mp hGf
  obtain ⟨c, hr, habs⟩ := complete hb SC.extensible hwf hEf hcf hfull
  exact ⟨c, hr, habs ▸ hpre⟩

/-- Under SC and for `Bad` closed under extension, a set `K` of bounded
budgets is enough if every budget that is `0` outside the threads of `P` is
below a member of `K`. -/
theorem safe_iff_forest_cofinal {Bad : Set Graph} (hext : ExtClosed P Bad)
    {K : Set (Tid → ℕ)} (hbd : ∀ κ ∈ K, ∃ n, ∀ t, κ t ≤ n)
    (hcof : ∀ κ : Tid → ℕ, (∀ t, t ∉ P.threads → κ t = 0) → ∃ κ' ∈ K, ∀ t, κ t ≤ κ' t) :
    Safe P SC Bad ↔ ∀ κ ∈ K, ∀ c, Reach (P.trunc κ) SC c → c.abs ∉ Bad := by
  constructor
  · intro hs κ _ c hr
    exact hs.reach_trunc hr
  · intro h G hG hbad
    obtain ⟨hw, hE, hc⟩ := greach_iff.mp hG
    obtain ⟨κ, hκ, hle⟩ := hcof G.cnt (fun t ht => hE.cnt_of_not_mem hw ht)
    obtain ⟨n, hn⟩ := hbd κ hκ
    obtain ⟨c, hr, hpre⟩ := forest_cover hG hn hle
    obtain ⟨hwc, hEc, hcc, -⟩ := hr.trunc_sound
    exact h κ hκ c hr (hext G c.abs ⟨hw, hE, hc⟩ ⟨hwc, hEc, hcc⟩ hbad hpre)

/-- Under SC and for `Bad` closed under extension, the constant budgets are
enough. -/
theorem safe_iff_forest_uniform {Bad : Set Graph} (hext : ExtClosed P Bad) :
    Safe P SC Bad ↔ ∀ (n : ℕ) (c : Config), Reach (P.trunc (fun _ => n)) SC c → c.abs ∉ Bad := by
  have h := safe_iff_forest_cofinal (P := P) hext (K := Set.range (fun (n : ℕ) (_ : Tid) => n))
    (by rintro _ ⟨n, rfl⟩; exact ⟨n, fun _ => le_refl _⟩)
    (fun κ h0 => ⟨fun _ => (P.threads.map κ).sum, ⟨_, rfl⟩, fun t => by
      by_cases ht : t ∈ P.threads
      · exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ht)
      · rw [h0 t ht]; exact Nat.zero_le _⟩)
  rw [h]
  constructor
  · intro h' n c hr
    exact h' _ ⟨n, rfl⟩ c hr
  · rintro h' _ ⟨n, rfl⟩ c hr
    exact h' n c hr

end Trust
