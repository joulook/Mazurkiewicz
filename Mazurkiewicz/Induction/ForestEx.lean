import Mazurkiewicz.Induction.ForestNest

/-!
# The bounded forest: starvation under thread first, and two examples

The scheduler order of the port is thread first. This file shows, for that
order, why the tree of an unbounded program is not enough and why the trees
of the forest are not nested.

* `Reach.tid_eq_of_least_runs_forever` (starvation): if the least thread of
  `P` never terminates, every event of every node of the tree of `P` belongs
  to that thread.
* `first_event_not_covered`, `not_safe_and_tree_not_bad`,
  `exists_forest_bad_leaf`: if moreover another thread has a first action,
  the graph with that action alone is a consistent execution of `P` and is a
  prefix of no node of the tree of `P`; `P` is not safe for "that thread has
  an event" although no node of its tree is bad; some tree of the forest has
  a bad leaf.
* `Examples.unfairEx`: thread 1 writes for ever, thread 2 writes once; the
  instances `unfairEx_not_safe_and_tree_not_bad` and, with the bad graphs
  "some event writes `err`", `unfairEx_not_safe_err_and_tree_not_bad`.
* `Examples.wwEver`, `wwEver_not_nested`: two threads that write for ever;
  `(1,1) ≤ (2,1)`, and the tree of the budget `(1,1)` has a node whose graph
  is the graph of no node of the tree of the budget `(2,1)`;
  `wwEver_bud11_not_closed`: the budget `(1,1)` is not closed.
-/

namespace Trust

open Program

variable {P : Program} {M : Model}

theorem mem_addMax_self (G : Graph) (e : TEv) : e ∈ (G.addMax e).events := by
  rw [Graph.addMax_events]
  exact Finset.mem_insert_self _ _

/-- After a step, the events are the added event and events of the source. -/
theorem StepL.order_subset {c c' : Config} {e : TEv} {k : Kind} (h : StepL P M c e k c') :
    ∀ d ∈ c'.order, d = e ∨ d ∈ c.order := by
  cases h with
  | read _ _ _ _ _ =>
    intro d hd
    exact List.mem_cons.mp hd
  | write _ _ _ _ _ =>
    intro d hd
    exact List.mem_cons.mp hd
  | revisit _ _ _ _ _ _ _ _ _ =>
    intro d hd
    rcases List.mem_cons.mp hd with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (List.mem_filter.mp h1).1

/-- If the least thread `t0` of `P` has an action at `G`, the next event of
`G` belongs to `t0`. -/
theorem Program.IsNext.tid_eq_of_least {t0 : Tid} (ht0 : t0 ∈ P.threads)
    (hmin : ∀ t ∈ P.threads, t0 ≤ t) {G : Graph} (hrun : P.step t0 (G.trace t0) ≠ none)
    {e : TEv} (h : P.IsNext G e) : e.tid = t0 := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hrun
  have he0 : (⟨t0, G.cnt t0, a⟩ : TEv) ∈ P.avail G := mem_avail_iff.mpr ⟨ht0, rfl, ha⟩
  by_contra hne
  have hne' : (⟨t0, G.cnt t0, a⟩ : TEv) ≠ e := fun h' => hne (h' ▸ rfl)
  have hge := hmin e.tid (mem_avail_iff.mp h.1).1
  rcases h.2 _ he0 hne' with h1 | h1 | h1
  · exact absurd h1 (Nat.not_lt.mpr hge)
  · exact hne h1.1
  · exact hne h1.1

/-- Starvation under thread first: if the least thread of `P` never
terminates, every event of every node of the tree of `P` belongs to it. -/
theorem Reach.tid_eq_of_least_runs_forever {t0 : Tid} (ht0 : t0 ∈ P.threads)
    (hmin : ∀ t ∈ P.threads, t0 ≤ t) (hrun : ∀ u, P.step t0 u ≠ none) {c : Config}
    (h : Reach P M c) : ∀ e ∈ c.order, e.tid = t0 := by
  unfold Reach at h
  induction h with
  | refl =>
    intro e he
    exact absurd he List.not_mem_nil
  | tail _ hs ih =>
    obtain ⟨e, k, hs⟩ := hs
    intro d hd
    rcases hs.order_subset d hd with rfl | hd'
    · exact hs.isNext.tid_eq_of_least ht0 hmin (hrun _)
    · exact ih d hd'

/-- The tree of an unbounded program does not cover its executions: if the
least thread of `P` never terminates and another thread `t1` has a first
action `a`, the initial graph with the event `(t1, 0, a)` added maximally is a
consistent execution of `P` and is a prefix of the graph of no node of the
tree of `P`. -/
theorem first_event_not_covered (hM : M.Extensible) {t0 t1 : Tid} (ht0 : t0 ∈ P.threads)
    (hmin : ∀ t ∈ P.threads, t0 ≤ t) (hrun : ∀ u, P.step t0 u ≠ none)
    (ht1 : t1 ∈ P.threads) (hne : t1 ≠ t0) {a : Act} (ha : P.step t1 [] = some a) :
    GReach P M ((Graph.init P.mem).addMax ⟨t1, 0, a⟩) ∧
      ∀ c, Reach P M c → ¬ ((Graph.init P.mem).addMax ⟨t1, 0, a⟩).IsPrefixOf c.abs := by
  have hav : (⟨t1, 0, a⟩ : TEv) ∈ P.avail (Graph.init P.mem) :=
    mem_avail_iff.mpr ⟨ht1, by simp [Graph.cnt, Graph.init], by
      have : (Graph.init P.mem).trace t1 = [] := by
        apply List.eq_nil_of_length_eq_zero
        rw [Graph.trace_length]
        simp [Graph.cnt, Graph.init]
      rw [this]; exact ha⟩
  have hidx := idx_eq_of_mem_avail hav
  have hmem := mem_addMax_self (Graph.init P.mem) (⟨t1, 0, a⟩ : TEv)
  refine ⟨greach_iff.mpr
    ⟨(Graph.init_wf _).addMax hidx, (exec_init P).addMax (Graph.init_wf _) hav,
      hM.cons_addMax (Graph.init_wf _) (M.cons_init _) hidx⟩, ?_⟩
  rintro c hc ⟨s, -, hs⟩
  rw [hs, Graph.restrict_events] at hmem
  have := hc.tid_eq_of_least_runs_forever ht0 hmin hrun _
    (List.mem_toFinset.mp (Finset.mem_inter.mp hmem).1)
  exact hne this

/-- The tree of `P` alone does not decide safety: under the hypotheses of
`first_event_not_covered`, `P` is not safe for "thread `t1` has an event",
and no node of the tree of `P` is bad. -/
theorem not_safe_and_tree_not_bad (hM : M.Extensible) {t0 t1 : Tid} (ht0 : t0 ∈ P.threads)
    (hmin : ∀ t ∈ P.threads, t0 ≤ t) (hrun : ∀ u, P.step t0 u ≠ none)
    (ht1 : t1 ∈ P.threads) (hne : t1 ≠ t0) {a : Act} (ha : P.step t1 [] = some a) :
    ¬ Safe P M {G | ∃ e ∈ G.events, e.tid = t1} ∧
      ∀ c, Reach P M c → c.abs ∉ {G : Graph | ∃ e ∈ G.events, e.tid = t1} := by
  obtain ⟨hG, -⟩ := first_event_not_covered hM ht0 hmin hrun ht1 hne ha
  refine ⟨fun hs => hs _ hG ⟨⟨t1, 0, a⟩, mem_addMax_self _ _, rfl⟩, ?_⟩
  rintro c hc ⟨e, he, het⟩
  exact hne (het ▸ hc.tid_eq_of_least_runs_forever ht0 hmin hrun e (List.mem_toFinset.mp he))

/-- The forest finds what the tree misses: under the same hypotheses, some
tree of the forest has a bad leaf. -/
theorem exists_forest_bad_leaf (hM : M.Extensible) {t0 t1 : Tid} (ht0 : t0 ∈ P.threads)
    (hmin : ∀ t ∈ P.threads, t0 ≤ t) (hrun : ∀ u, P.step t0 u ≠ none)
    (ht1 : t1 ∈ P.threads) (hne : t1 ≠ t0) {a : Act} (ha : P.step t1 [] = some a) :
    ∃ (κ : Tid → ℕ) (c : Config), Reach (P.trunc κ) M c ∧ IsLeaf (P.trunc κ) M c ∧
      c.abs ∈ {G : Graph | ∃ e ∈ G.events, e.tid = t1} := by
  obtain ⟨hG, -⟩ := first_event_not_covered hM ht0 hmin hrun ht1 hne ha
  obtain ⟨hw, hE, hc⟩ := greach_iff.mp hG
  obtain ⟨-, c, hr, habs, hl⟩ := forest_complete hM hw hE hc
  exact ⟨_, c, hr, hl, habs ▸ ⟨⟨t1, 0, a⟩, mem_addMax_self _ _, rfl⟩⟩

namespace Examples

/-- Thread 1 performs `x := 1` for ever; thread 2 performs `err := 1` once.
Locations `x = 0`, `err = 1`. -/
def unfairEx : Program where
  threads := [1, 2]
  threads_nodup := by decide
  step := fun t u =>
    match t, u with
    | 1, _ => some (.write 0 1)
    | 2, [] => some (.write 1 1)
    | _, _ => none
  mem := fun _ => 0
  step_none := by
    intro t ht
    match t with
    | 1 | 2 => simp at ht
    | 0 => rfl
    | _ + 3 => rfl

/-- `unfairEx` is not safe for "thread 2 has an event" under SC, and no node
of its tree is bad. -/
theorem unfairEx_not_safe_and_tree_not_bad :
    ¬ Safe unfairEx SC {G | ∃ e ∈ G.events, e.tid = 2} ∧
      ∀ c, Reach unfairEx SC c → c.abs ∉ {G : Graph | ∃ e ∈ G.events, e.tid = 2} :=
  not_safe_and_tree_not_bad SC.extensible (t0 := 1) (t1 := 2) (a := .write 1 1)
    (by decide) (by decide) (fun _ => by simp [unfairEx]) (by decide) (by decide) rfl

/-- Example 4 of the note with its own set of bad graphs, "some event writes
`err`": `unfairEx` is not safe for it under SC, and no node of its tree is
bad. -/
theorem unfairEx_not_safe_err_and_tree_not_bad :
    ¬ Safe unfairEx SC {G | ∃ e ∈ G.events, ∃ v, e.act = .write 1 v} ∧
      ∀ c, Reach unfairEx SC c →
        c.abs ∉ {G : Graph | ∃ e ∈ G.events, ∃ v, e.act = .write 1 v} := by
  have h1 : (1 : Tid) ∈ unfairEx.threads := by decide
  have hmin : ∀ t ∈ unfairEx.threads, 1 ≤ t := by decide
  have hrun : ∀ u, unfairEx.step 1 u ≠ none := fun _ => by simp [unfairEx]
  obtain ⟨hG, -⟩ := first_event_not_covered SC.extensible (t1 := 2) (a := .write 1 1)
    h1 hmin hrun (by decide) (by decide) rfl
  refine ⟨fun hs => hs _ hG ⟨⟨2, 0, .write 1 1⟩, mem_addMax_self _ _, 1, rfl⟩, ?_⟩
  rintro c hc ⟨e, he, v, hv⟩
  have ht := hc.tid_eq_of_least_runs_forever h1 hmin hrun e (List.mem_toFinset.mp he)
  have hE := hc.sound.2.2.2.2 e he
  rw [ht] at hE
  simp only [unfairEx, Option.some.injEq] at hE
  rw [← hE] at hv
  simp at hv

/-- Thread 1 performs `x := 1` for ever; thread 2 performs `y := 1` for ever.
Locations `x = 0`, `y = 1`. -/
def wwEver : Program where
  threads := [1, 2]
  threads_nodup := by decide
  step := fun t _ =>
    match t with
    | 1 => some (.write 0 1)
    | 2 => some (.write 1 1)
    | _ => none
  mem := fun _ => 0
  step_none := by
    intro t ht
    match t with
    | 1 | 2 => simp at ht
    | 0 => rfl
    | _ + 3 => rfl

/-- The budget `(1,1)`. -/
def bud11 : Tid → ℕ := fun t => if t = 1 then 1 else if t = 2 then 1 else 0

/-- The budget `(2,1)`. -/
def bud21 : Tid → ℕ := fun t => if t = 1 then 2 else if t = 2 then 1 else 0

theorem wwEver_step_ne_read {t : Tid} {u : List (Option Val)} {a : Act} {x : Loc}
    (h : wwEver.step t u = some a) : a ≠ .read x := by
  rintro rfl
  match t with
  | 1 => simp [wwEver] at h
  | 2 => simp [wwEver] at h
  | 0 => simp [wwEver] at h
  | _ + 3 => simp [wwEver] at h

/-- In the tree of `wwEver|(2,1)`, a node with an event of thread 2 has the
second event of thread 1. -/
theorem wwEver21_inv {c : Config} (h : Reach (wwEver.trunc bud21) SC c) :
    (∃ e ∈ c.order, e.tid = 2) → (⟨1, 1, .write 0 1⟩ : TEv) ∈ c.order := by
  unfold Reach at h
  induction h with
  | refl =>
    rintro ⟨e, he, -⟩
    exact absurd he List.not_mem_nil
  | @tail b c' hb hs ih =>
    have hb' : Reach (wwEver.trunc bud21) SC b := hb
    obtain ⟨hw, -, -, hE⟩ := hb'.sound
    obtain ⟨e, k, hs⟩ := hs
    cases hs with
    | read _ h1 h2 _ _ =>
      have := (mem_avail_iff.mp h1.1).2.2
      exact absurd h2 (wwEver_step_ne_read (trunc_step_eq_some.mp this).2)
    | revisit _ _ _ h3 h4 _ _ _ _ =>
      have := hE.2 _ (List.mem_toFinset.mpr h3)
      exact absurd h4 (wwEver_step_ne_read (trunc_step_eq_some.mp this).2)
    | write _ h1 _ _ _ =>
      rintro ⟨d, hd, hd2⟩
      refine List.mem_cons_of_mem _ ?_
      rcases List.mem_cons.mp hd with rfl | hd'
      · have hnone : (wwEver.trunc bud21).step 1 (b.abs.trace 1) = none := by
          by_contra hne
          have := h1.tid_eq_of_least (t0 := 1) (by decide) (by decide) hne
          exact absurd (this.symm.trans hd2) (by decide)
        have hle : 2 ≤ b.abs.cnt 1 := by
          rcases trunc_step_eq_none.mp hnone with h' | h'
          · rw [Graph.trace_length] at h'
            exact h'
          · simp [wwEver] at h'
        obtain ⟨e1, he1, ht, hi⟩ := (hw.1.exists_idx_iff 1 1).mpr hle
        have hact := (trunc_step_eq_some.mp (hE.2 e1 he1)).2
        rw [ht] at hact
        have : e1 = ⟨1, 1, .write 0 1⟩ := by
          cases e1
          simp only [wwEver, Option.some.injEq] at hact
          simp_all
        exact this ▸ List.mem_toFinset.mp he1
      · exact ih ⟨d, hd', hd2⟩

/-- Example 2 of the note (`plan/ind/DP-F3.md`): the trees of the forest are
not nested. `(1,1) ≤ (2,1)`, and the tree of `wwEver|(1,1)` has a node whose
graph is the graph of no node of the tree of `wwEver|(2,1)`. -/
theorem wwEver_not_nested :
    (∀ t, bud11 t ≤ bud21 t) ∧
      ∃ c, Reach (wwEver.trunc bud11) SC c ∧
        ∀ c', Reach (wwEver.trunc bud21) SC c' → c'.abs ≠ c.abs := by
  refine ⟨fun t => by unfold bud11 bud21; split_ifs <;> omega, ?_⟩
  have hav : (⟨2, 0, .write 1 1⟩ : TEv) ∈ wwEver.avail (Graph.init wwEver.mem) :=
    mem_avail_iff.mpr ⟨by decide, by simp [Graph.cnt, Graph.init], rfl⟩
  have hidx := idx_eq_of_mem_avail hav
  have hG : GReach wwEver SC ((Graph.init wwEver.mem).addMax ⟨2, 0, .write 1 1⟩) :=
    greach_iff.mpr ⟨(Graph.init_wf _).addMax hidx, (exec_init _).addMax (Graph.init_wf _) hav,
      SC.extensible.cons_addMax (Graph.init_wf _) (SC.cons_init _) hidx⟩
  have hcnt : ∀ t, ((Graph.init wwEver.mem).addMax ⟨2, 0, .write 1 1⟩).cnt t ≤ bud11 t := by
    intro t
    unfold Graph.cnt
    rw [Graph.addMax_events]
    by_cases ht : t = 2
    · subst ht
      exact (Finset.card_filter_le _ _).trans (by simp [Graph.init, bud11])
    · have : (insert (⟨2, 0, .write 1 1⟩ : TEv) (Graph.init wwEver.mem).events).filter
          (fun e => e.tid = t) = ∅ := by
        simp [Graph.init, Finset.filter_singleton, Ne.symm ht]
      rw [this]
      simp
  obtain ⟨c, hr, s, -, hs⟩ := forest_cover hG (n := 1)
    (fun t => by unfold bud11; split_ifs <;> omega) hcnt
  have hb0 : (⟨2, 0, .write 1 1⟩ : TEv) ∈ c.order := by
    have h : (⟨2, 0, .write 1 1⟩ : TEv) ∈
        ((Graph.init wwEver.mem).addMax ⟨2, 0, .write 1 1⟩).events := by
      rw [Graph.addMax_events]; exact Finset.mem_insert_self _ _
    rw [hs, Graph.restrict_events] at h
    exact List.mem_toFinset.mp (Finset.mem_inter.mp h).1
  obtain ⟨hw, -, -, hle⟩ := hr.trunc_sound
  have ha1 : (⟨1, 1, .write 0 1⟩ : TEv) ∉ c.order := by
    intro h
    have h1 := hw.idx_lt_cnt (List.mem_toFinset.mpr h)
    have h2 := hle 1
    simp [bud11] at h2
    simp at h1
    omega
  refine ⟨c, hr, fun c' hr' heq => ha1 ?_⟩
  have hev : c'.order.toFinset = c.order.toFinset := congrArg Graph.events heq
  have hb0' : (⟨2, 0, .write 1 1⟩ : TEv) ∈ c'.order :=
    List.mem_toFinset.mp (hev ▸ List.mem_toFinset.mpr hb0)
  have := wwEver21_inv hr' ⟨_, hb0', rfl⟩
  exact List.mem_toFinset.mp (hev ▸ List.mem_toFinset.mpr this)

/-- The budget `(1,1)` is not closed for `wwEver`, in agreement with
`Reach.trunc_mono`. -/
theorem wwEver_bud11_not_closed : ¬ wwEver.ClosedBudget bud11 := by
  rw [closedBudget_iff]
  intro h
  exact h 2 (by decide) (by decide) 1 (by decide) (by decide)

end Examples

end Trust
