import Mazurkiewicz.Induction.Decide.Terms
import Mazurkiewicz.Induction.CutBar
import Mazurkiewicz.Induction.KInductive

/-!
# The round rule is not sound

`induction-popl`, `cuts.tex`, rem:rounds, for plain programs under SC.

The remark considers the following *round rule*: "`B` is a set of values of
graphs in which all threads are at cut states, with `α(G_init) ∈ B`; from every
`G` with `α(G) ∈ B` one considers the fragments `H` in which every thread
performs at most one segment, and requires that `G ⊙ H` is not bad, and that
`α(G ⊙ H) ∈ B` whenever all threads are again at cut states in `G ⊙ H`. This
rule is not sound." The counterexample: thread `1` repeats "read `x`; write
`v + 1` to `x` if the value read is `v`", thread `2` repeats "read `x`, read
`x`, write `0` to `z`"; `Bad`: for some `j` the reads of thread `2` with
indices `3j`, `3j+1` return `v`, `v' ≥ v + 2`; `α` the identity, `B` the
reachable non-bad graphs with both threads at the heads of their loops. The rule
accepts `B`, but a reachable bad graph exists.

Where the claims are.

* The rule: `AtCut` (all listed threads are at cut states), `OneSegment` (every
  thread performs at most one segment in the fragment), `RoundRule`.
* The program, the cut states and the property: `Rounds.rr`, `Rounds.headLen`,
  `Rounds.cutRR`, `Rounds.BadR`, `Rounds.Brr`. "The cut states are the heads of
  the two loops": `Rounds.mem_cutRR_iff` (the class of a trace is a cut state
  iff the trace has the length of a loop head). The paper's "each is one local
  state" (all loop-head traces of a thread are future-equivalent) is true for
  this program but is NOT stated here.
* "The round rule accepts `B`": `Rounds.rounds_accepts`. The values of `Brr`
  are realised: `Rounds.brr_realised`.
* "The following graph is reachable and bad": `Rounds.rounds_bad_reachable`,
  the value of the term `[1, 0, 0, 0, 0, 1]` (head = last step): Lean thread
  `1` reads, Lean thread `0` performs four events (two segments), Lean thread
  `1` reads again. Its trace of thread `1` is `[some 0, some 2]`, by evaluation
  in the kernel (`decide +kernel` on `valtCfg`, `Induction/Decide/Terms.lean`).
* "This rule is not sound": `Rounds.rounds_unsound`.

How the prose is read here; where the Lean statements are weaker or more
restricted than the paper's.

* As elsewhere, threads `1`, `2` of the paper are `0`, `1`; the locations `x`,
  `z` are `0`, `1`; `Tid`, `Loc`, `Val` are `ℕ`, so "`v ∈ ℕ`, and `0`
  otherwise" becomes: the written value is `v + 1` when the last entry of the
  trace is `some v`, and `0` otherwise (the `0` case does not occur in
  executions).
* "The reads of thread `2` with indices `3j` and `3j+1`": the indices are the
  event indices of def:graph (positions in the trace of the thread, from `0`),
  not a numbering of the reads alone: the events `3j`, `3j+1` of Lean thread
  `1` are the two reads of its round `j`, and `3j+2` is its write. This
  reading is needed: if the reads alone were numbered, the reads `3`, `4`
  would lie in different rounds, a run by rounds would reach a bad graph, and
  the rule would not accept `B`.
* The round rule is prose in the paper; `AtCut`, `OneSegment` and `RoundRule`
  are our formal reading of it.
  - "`B` is a set of values of graphs in which all threads are at cut states" is
    read as: every execution whose value is in `B` has all its threads at cut
    states (the first conjunct of `RoundRule`). For `α` the identity this is the
    same as "some graph with that value".
  - "the fragments `H` in which every thread performs at most one segment" is
    read strictly (`OneSegment`): `H` is reachable in the residual program
    `P_{h(G)}`, and no non-empty *proper* prefix of the trace of a thread in `H`
    leads to a cut state; that is, a thread stops before or at its first cut
    state after `G`. It may stop anywhere inside the segment. Among the
    readings that forbid starting a second segment this one admits the most
    fragments, so acceptance under it gives acceptance under each of them.
  - `RoundRule` permits elements of `B` that are not realised (not the value
    of any execution). They do not matter: the rule quantifies over executions
    `G` with `α G ∈ B` only, and (`conf ∘ α = h`) equal abstract values give
    equal local states. For the example, every element of `Brr` is realised
    (`Rounds.brr_realised`).
  - "is not bad" is `G ⊙ H ∉ Bad` for the given `Bad : Set Graph`, not through
    an abstract `Abad`. `RoundRule` does not ask that the abstraction is
    compositional (the paper's standing assumption in that section); the
    identity abstraction of the example is.
  - Other readings of "at most one segment". If only complete segments are
    considered, fewer fragments are tested and the counterexample stands. If
    a thread may complete one segment and start the next, the argument below
    still gives acceptance (thread `0` then performs at most three events and
    still one write); this variant is not formalised. If a thread may complete
    two segments, the bad graph is among the fragments tested and the example
    shows nothing. So the unsoundness is proved for the strict reading only.
* The initial memory of `Rounds.rr` is `0` at every location; the paper asks
  `μ(x) = 0` only.
* `rounds_accepts` is proved for this strict reading of "one segment". The
  argument: in `H`, thread `0` performs at most one read and one write (the
  bound comes from `OneSegment` at the cut of length `2`); its read returns
  `μ(x)` of `G` (the write comes after it), so the only write to `x` in `H`
  writes `μ(x) + 1`; so every read of thread `1` in `H` returns `μ(x)` or
  `μ(x) + 1`. A pair of reads `3j`, `3j+1` of thread `1` lies inside `G`
  (not bad, since `G ∈ B`) or inside `H` (the trace of thread `1` in `G` has a
  length divisible by `3`). This is the paper's argument ("the two reads of
  the segment of thread `2` in `H` differ by at most `1`").
-/

namespace Trust

open Program

variable {P : Program} {A : Type}

/-- All listed threads are at cut states in `G`. -/
def AtCut (C : ∀ t, Set (St (P.step t))) (G : Graph) : Prop :=
  ∀ t ∈ P.threads, St.mk (P.step t) (G.trace t) ∈ C t

/-- In the fragment `H` after `G` every thread performs at most one segment
(strict reading): no non-empty proper prefix of its trace in `H` leads to a cut
state, i.e. a thread stops before or at its first cut state after `G`. -/
def OneSegment (C : ∀ t, Set (St (P.step t))) (G H : Graph) : Prop :=
  ∀ t ∈ P.threads, ∀ x, x ≠ [] → x <+: H.trace t → x ≠ H.trace t →
    St.mk (P.step t) (G.trace t ++ x) ∉ C t

/-- The round rule of rem:rounds (our reading of the prose): the executions with
a value in `B` are at cut states; `α(G_init) ∈ B`; for every execution `G` with
`α G ∈ B` and every fragment `H` of the residual program in which every thread
performs at most one segment, `G ⊙ H` is not bad, and its value is in `B` when
all threads are at cut states again. Elements of `B` that are not realised are
permitted; they play no role (equal abstract values give equal local states). -/
def RoundRule (Abs : Abstraction P A) (C : ∀ t, Set (St (P.step t))) (Bad : Set Graph)
    (B : Set A) : Prop :=
  (∀ G, ExecSC P G → Abs.α G ∈ B → AtCut C G) ∧ Abs.α (Graph.init P.mem) ∈ B ∧
  ∀ G, ExecSC P G → Abs.α G ∈ B → ∀ H, GReach (P.residual G.trace G.memOf) SC H →
    OneSegment C G H → G.comp H ∉ Bad ∧ (AtCut C (G.comp H) → Abs.α (G.comp H) ∈ B)

namespace Rounds

/-- The program of rem:rounds. Thread `0`: read `x`; write `v + 1` to `x` if the
read returned `v`, `0` otherwise. Thread `1`: read `x`, read `x`, write `0` to
`z`. `x = 0`, `z = 1`, initial memory `0`. -/
def rr : Program where
  threads := [0, 1]
  threads_nodup := by decide
  step := fun t u => match t with
    | 0 => if u.length % 2 = 0 then some (.read 0)
           else some (.write 0 (match u.getLast? with | some (some v) => v + 1 | _ => 0))
    | 1 => if u.length % 3 = 2 then some (.write 1 0) else some (.read 0)
    | _ => none
  mem := fun _ => 0
  step_none := by
    intro t ht
    match t with
    | 0 | 1 => simp at ht
    | _ + 2 => rfl

/-- The loop heads: traces of even length for thread `0`, of a length
divisible by `3` for thread `1`. -/
def headLen (t : Tid) (u : List (Option Val)) : Prop :=
  (t = 0 → u.length % 2 = 0) ∧ (t = 1 → u.length % 3 = 0)

/-- The cut states: the local states of the loop heads. -/
def cutRR : ∀ t, Set (St (rr.step t)) := fun t => {s | ∃ u, St.mk (rr.step t) u = s ∧ headLen t u}

/-! ### The steps of `rr` -/

theorem rr_step0 (w : List (Option Val)) :
    rr.step 0 w = if w.length % 2 = 0 then some (.read 0)
      else some (.write 0 (match w.getLast? with | some (some v) => v + 1 | _ => 0)) := rfl

theorem rr_step0_even {w : List (Option Val)} (h : w.length % 2 = 0) :
    rr.step 0 w = some (.read 0) := by
  rw [rr_step0, ite_eq_left_of_eq_true _ _ (eq_true h)]

theorem rr_step0_read {w : List (Option Val)} (h : rr.step 0 w = some (.read 0)) :
    w.length % 2 = 0 := by
  by_contra hne
  rw [rr_step0, ite_eq_right_of_eq_false _ _ (eq_false hne)] at h
  cases h

theorem rr_step0_snoc {w : List (Option Val)} (v : Val) (h : w.length % 2 = 0) :
    rr.step 0 (w ++ [some v]) = some (.write 0 (v + 1)) := by
  have hl : ¬ ((w ++ [some v]).length % 2 = 0) := by
    rw [List.length_append]
    simp only [List.length_singleton]
    omega
  rw [rr_step0, ite_eq_right_of_eq_false _ _ (eq_false hl), List.getLast?_concat]

theorem rr_step1 (w : List (Option Val)) :
    rr.step 1 w = if w.length % 3 = 2 then some (.write 1 0) else some (.read 0) := rfl

theorem rr_step1_cases (w : List (Option Val)) :
    rr.step 1 w = some (.write 1 0) ∨ rr.step 1 w = some (.read 0) := by
  rw [rr_step1]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- rem:rounds, "the cut states are the heads of the two loops": the class of a
trace is a cut state iff the trace has the length of a loop head. (That each
cut is a single local state is not stated.) -/
theorem mem_cutRR_iff (t : Tid) (u : List (Option Val)) :
    St.mk (rr.step t) u ∈ cutRR t ↔ headLen t u := by
  constructor
  · rintro ⟨u', hu', hh⟩
    have hf : FutEq (rr.step t) u' u := St.mk_eq_mk.mp hu'
    refine ⟨fun ht => ?_, fun ht => ?_⟩
    · subst ht
      have h0 := hh.1 rfl
      have he := hf []
      rw [List.append_nil, List.append_nil, rr_step0_even h0] at he
      exact rr_step0_read he.symm
    · subst ht
      have h1 := hh.2 rfl
      have he := hf []
      have he' := hf [none]
      rw [List.append_nil, List.append_nil, rr_step1, rr_step1,
        ite_eq_right_of_eq_false _ _ (eq_false (show ¬ (u'.length % 3 = 2) by omega))] at he
      rw [rr_step1, rr_step1, List.length_append, List.length_append,
        ite_eq_right_of_eq_false _ _
          (eq_false (show ¬ ((u'.length + [none].length) % 3 = 2) by
            simp only [List.length_singleton]; omega))] at he'
      simp only [List.length_singleton] at he'
      split_ifs at he he' with h2 h3 <;>
        first | omega | exact Act.noConfusion (Option.some.inj he) |
          exact Act.noConfusion (Option.some.inj he')
  · intro h
    exact ⟨u, rfl, h⟩

/-- `Bad` of rem:rounds: for some `j`, the events of thread `1` with indices
`3j`, `3j+1` (trace positions; the two reads of round `j`) return `v`,
`v' ≥ v + 2`. -/
def BadR : Set Graph :=
  {G | ∃ j v v', (G.trace 1)[3 * j]? = some (some v) ∧ (G.trace 1)[3 * j + 1]? = some (some v') ∧
    v + 2 ≤ v'}

/-- `B` of rem:rounds: the reachable graphs that are not bad and have both
threads at the heads of their loops. -/
def Brr : Set Graph := {G | GReach rr SC G ∧ G ∉ BadR ∧ AtCut cutRR G}

/-- Every element of `Brr` is realised (for the identity abstraction). -/
theorem brr_realised : ∀ G ∈ Brr, (Abstraction.identity rr).Realised G :=
  fun G hG => ⟨G, greach_sc_iff.mp hG.1, rfl⟩

/-! ### Fragments after a loop head -/

/-- A maximal extension appends one entry to the trace of its thread. -/
theorem addMax_trace_memOf {H : Graph} (hW : H.Wf) {e : TEv} (hidx : e.idx = H.cnt e.tid) :
    ∃ o, (∀ t, (H.addMax e).trace t = if t = e.tid then H.trace t ++ [o] else H.trace t) ∧
      (∀ x, e.act = .read x → o = some (H.memOf x) ∧ (H.addMax e).memOf = H.memOf) ∧
      (∀ x v, e.act = .write x v →
        o = none ∧ (H.addMax e).memOf = Function.update H.memOf x v) := by
  cases hact : e.act with
  | read x =>
    refine ⟨some (H.memOf x), Graph.trace_addMax_read hW hidx hact, fun x' h => ?_,
      fun x' v h => (by cases h)⟩
    cases h
    exact ⟨rfl, Graph.memOf_addMax_read hact⟩
  | write x v =>
    have hw : e.IsWrite := by simp [TEv.IsWrite, hact, Act.IsWrite]
    refine ⟨none, Graph.trace_addMax_write hW hidx hw, fun x' h => (by cases h),
      fun x' v' h => ?_⟩
    cases h
    exact ⟨rfl, Graph.memOf_addMax_write hW hact⟩

/-- The invariant of the fragments after a loop head, with `m` the value of `x`
in `G`: thread `0` has done nothing, its read (of `m`), or its read and its
write (of `m + 1`), or at least three events; and while it has at most two
events, every read of thread `1` returns `m` or `m + 1`. -/
def Inv (m : Val) (H : Graph) : Prop :=
  ((H.trace 0 = [] ∧ H.memOf 0 = m) ∨ (H.trace 0 = [some m] ∧ H.memOf 0 = m) ∨
    (H.trace 0 = [some m, none] ∧ H.memOf 0 = m + 1) ∨ 3 ≤ (H.trace 0).length) ∧
  ((H.trace 0).length ≤ 2 → ∀ o ∈ H.trace 1, o = none ∨ o = some m ∨ o = some (m + 1))

theorem Inv.memOf {m : Val} {H : Graph} (hI : Inv m H) (hl : (H.trace 0).length ≤ 2) :
    H.memOf 0 = m ∨ H.memOf 0 = m + 1 := by
  rcases hI.1 with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h
  · omega

theorem inv_init (u : Tid → List (Option Val)) (μ : Loc → Val) :
    Inv (μ 0) (Graph.init (rr.residual u μ).mem) := by
  refine ⟨Or.inl ⟨Graph.trace_init _ _, rfl⟩, fun _ o ho => ?_⟩
  rw [Graph.trace_init] at ho
  cases ho

theorem inv_step {u : Tid → List (Option Val)} {μ : Loc → Val} (hu : (u 0).length % 2 = 0)
    {H : Graph} (hW : H.Wf) {e : TEv} (hav : e ∈ (rr.residual u μ).avail H)
    (hI : Inv (μ 0) H) : Inv (μ 0) (H.addMax e) := by
  obtain ⟨htid, hidx, hstep⟩ := mem_avail_iff.mp hav
  have htid' : e.tid ∈ rr.threads := htid
  have hstep' : rr.step e.tid (u e.tid ++ H.trace e.tid) = some e.act := by
    have h : (if e.tid ∈ rr.threads then rr.step e.tid (u e.tid ++ H.trace e.tid) else none) =
        some e.act := hstep
    rwa [ite_eq_left_of_eq_true _ _ (eq_true htid')] at h
  have h01 : e.tid = 0 ∨ e.tid = 1 := by simpa [rr] using htid'
  obtain ⟨o, htr, hrd, hwr⟩ := addMax_trace_memOf hW hidx
  obtain ⟨hJ, hK⟩ := hI
  rcases h01 with h0 | h1
  · -- a step of thread `0`
    have htr0 : (H.addMax e).trace 0 = H.trace 0 ++ [o] := by
      rw [htr, ite_eq_left_of_eq_true _ _ (eq_true h0.symm)]
    have htr1 : (H.addMax e).trace 1 = H.trace 1 := by
      have hne : ¬ (1 = e.tid) := by simp only [Tid] at *; omega
      rw [htr, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    rw [h0] at hstep'
    refine ⟨?_, fun hl => ?_⟩
    · rcases hJ with ⟨ht0, hm⟩ | ⟨ht0, hm⟩ | ⟨ht0, hm⟩ | hge
      · rw [ht0, List.append_nil, rr_step0_even hu] at hstep'
        obtain ⟨ho, hm'⟩ := hrd 0 (Option.some.inj hstep').symm
        refine Or.inr (Or.inl ⟨?_, ?_⟩)
        · rw [htr0, ht0, ho, hm]
          rfl
        · rw [hm', hm]
      · rw [ht0, rr_step0_snoc _ hu] at hstep'
        obtain ⟨ho, hm'⟩ := hwr 0 _ (Option.some.inj hstep').symm
        refine Or.inr (Or.inr (Or.inl ⟨?_, ?_⟩))
        · rw [htr0, ht0, ho]
          rfl
        · rw [hm', Function.update_self]
      · refine Or.inr (Or.inr (Or.inr ?_))
        rw [htr0, ht0]
        simp
      · refine Or.inr (Or.inr (Or.inr ?_))
        rw [htr0, List.length_append]
        omega
    · rw [htr1]
      apply hK
      rw [htr0, List.length_append] at hl
      simp only [List.length_singleton] at hl
      omega
  · -- a step of thread `1`
    have htr0 : (H.addMax e).trace 0 = H.trace 0 := by
      have hne : ¬ (0 = e.tid) := by simp only [Tid] at *; omega
      rw [htr, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    have htr1 : (H.addMax e).trace 1 = H.trace 1 ++ [o] := by
      rw [htr, ite_eq_left_of_eq_true _ _ (eq_true h1.symm)]
    rw [h1] at hstep'
    have hcase : (o = some (H.memOf 0) ∧ (H.addMax e).memOf 0 = H.memOf 0) ∨
        (o = none ∧ (H.addMax e).memOf 0 = H.memOf 0) := by
      rcases rr_step1_cases (u 1 ++ H.trace 1) with h | h
      · rw [h] at hstep'
        obtain ⟨ho, hm'⟩ := hwr 1 0 (Option.some.inj hstep').symm
        refine Or.inr ⟨ho, ?_⟩
        rw [hm', Function.update_of_ne (by decide)]
      · rw [h] at hstep'
        obtain ⟨ho, hm'⟩ := hrd 0 (Option.some.inj hstep').symm
        exact Or.inl ⟨ho, by rw [hm']⟩
    have hm0 : (H.addMax e).memOf 0 = H.memOf 0 := by
      rcases hcase with ⟨-, h⟩ | ⟨-, h⟩ <;> exact h
    refine ⟨?_, fun hl => ?_⟩
    · rw [htr0, hm0]
      exact hJ
    · rw [htr0] at hl
      intro o' ho'
      rw [htr1, List.mem_append] at ho'
      rcases ho' with ho' | ho'
      · exact hK hl o' ho'
      · rw [List.mem_singleton] at ho'
        subst ho'
        rcases hcase with ⟨ho, -⟩ | ⟨ho, -⟩
        · rw [ho]
          rcases Inv.memOf ⟨hJ, hK⟩ hl with h | h
          · exact Or.inr (Or.inl (by rw [h]))
          · exact Or.inr (Or.inr (by rw [h]))
        · exact Or.inl ho

/-- Every reachable graph of the residual program after a head of the loop of
thread `0` satisfies the invariant. -/
theorem inv_of_greach {u : Tid → List (Option Val)} {μ : Loc → Val} (hu : (u 0).length % 2 = 0)
    {H : Graph} (hH : GReach (rr.residual u μ) SC H) : Inv (μ 0) H := by
  have hm : MReach (rr.residual u μ) H := mreach_iff.mpr hH
  unfold MReach at hm
  clear hH
  induction hm with
  | refl => exact inv_init u μ
  | tail _ hs ih =>
    obtain ⟨t, hs⟩ := hs
    obtain ⟨⟨hW, -, -⟩, e, hav, -, rfl⟩ := mstep_iff.mp hs
    exact inv_step hu hW hav ih

/-- The main step of `rounds_accepts`: one round after a graph of `Brr` is not
bad. -/
theorem comp_not_badR {G H : Graph} (hG : ExecSC rr G) (hGb : G ∉ BadR) (hcut : AtCut cutRR G)
    (hH : GReach (rr.residual G.trace G.memOf) SC H) (hseg : OneSegment cutRR G H) :
    G.comp H ∉ BadR := by
  have hc0 : (G.trace 0).length % 2 = 0 :=
    ((mem_cutRR_iff 0 _).mp (hcut 0 (by simp [rr]))).1 rfl
  have hc1 : (G.trace 1).length % 3 = 0 :=
    ((mem_cutRR_iff 1 _).mp (hcut 1 (by simp [rr]))).2 rfl
  have hI : Inv (G.memOf 0) H := inv_of_greach (u := G.trace) hc0 hH
  have hlen0 : (H.trace 0).length ≤ 2 := by
    by_contra hlt
    refine hseg 0 (by simp [rr]) ((H.trace 0).take 2) ?_ (List.take_prefix _ _) ?_ ?_
    · intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this
      omega
    · intro h
      have := congrArg List.length h
      simp only [List.length_take] at this
      omega
    · rw [mem_cutRR_iff]
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      rw [List.length_append, List.length_take]
      omega
  have hvals := hI.2 hlen0
  have hval : ∀ v, some v ∈ H.trace 1 → v = G.memOf 0 ∨ v = G.memOf 0 + 1 := by
    intro v hv
    rcases hvals _ hv with h | h | h
    · cases h
    · exact Or.inl (Option.some.inj h)
    · exact Or.inr (Option.some.inj h)
  obtain ⟨hHW, hHE, -⟩ := greach_iff.mp hH
  obtain ⟨-, -, -, htr, -, -⟩ := Graph.comp_facts hG.1 hHW hHE.1
  rintro ⟨j, v, v', hv, hv', hle⟩
  rw [htr] at hv hv'
  by_cases hj : 3 * j + 1 < (G.trace 1).length
  · apply hGb
    refine ⟨j, v, v', ?_, ?_, hle⟩
    · rwa [List.getElem?_append_left (show 3 * j < (G.trace 1).length by omega)] at hv
    · rwa [List.getElem?_append_left hj] at hv'
  · rw [List.getElem?_append_right (show (G.trace 1).length ≤ 3 * j by omega)] at hv
    rw [List.getElem?_append_right (show (G.trace 1).length ≤ 3 * j + 1 by omega)] at hv'
    have h1 := hval v (List.mem_of_getElem? hv)
    have h2 := hval v' (List.mem_of_getElem? hv')
    simp only [Val] at h1 h2 hle
    omega

/-- rem:rounds: the round rule accepts `B` (for the strict reading of "one
segment", `OneSegment`). -/
theorem rounds_accepts : RoundRule (Abstraction.identity rr) cutRR BadR Brr := by
  refine ⟨fun G _ hB => hB.2.2, ?_, fun G hG hB H hH hseg => ?_⟩
  · refine ⟨Relation.ReflTransGen.refl, ?_, fun t _ => ?_⟩
    · rintro ⟨j, v, v', hv, -, -⟩
      change ((Graph.init rr.mem).trace 1)[3 * j]? = _ at hv
      rw [Graph.trace_init] at hv
      cases hv
    · change St.mk (rr.step t) ((Graph.init rr.mem).trace t) ∈ cutRR t
      rw [Graph.trace_init, mem_cutRR_iff]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
  · have hB' : G ∈ Brr := hB
    have hnb := comp_not_badR hG hB'.2.1 hB'.2.2 hH hseg
    exact ⟨hnb, fun hcut => ⟨(greach_comp hG hH).1, hnb, hcut⟩⟩

/-- rem:rounds: the graph "thread `1` reads `0` from `init`, then thread `0`
performs two segments, then thread `1` reads `2`" is reachable and bad. -/
theorem rounds_bad_reachable :
    ∃ G, valt rr [1, 0, 0, 0, 0, 1] = some G ∧ GReach rr SC G ∧ G ∈ BadR := by
  have hk : (valtCfg rr [1, 0, 0, 0, 0, 1]).map (fun c => c.trace 1) = some [some 0, some 2] := by
    decide +kernel
  cases hc : valtCfg rr [1, 0, 0, 0, 0, 1] with
  | none =>
    rw [hc] at hk
    cases hk
  | some c =>
    rw [hc] at hk
    have htr : c.trace 1 = [some 0, some 2] := Option.some.inj hk
    obtain ⟨hW, -⟩ := valtCfg_wf hc
    have hv : valt rr [1, 0, 0, 0, 0, 1] = some c.abs := by
      rw [valt_eq_valtCfg, hc]
      rfl
    refine ⟨c.abs, hv, valt_range.mp ⟨_, hv⟩, 0, 0, 2, ?_, ?_, le_refl _⟩
    · rw [← Config.trace_eq c hW, htr]
      rfl
    · rw [← Config.trace_eq c hW, htr]
      rfl

/-- rem:rounds: the round rule is not sound. -/
theorem rounds_unsound :
    RoundRule (Abstraction.identity rr) cutRR BadR Brr ∧ ¬ Safe rr SC BadR := by
  refine ⟨rounds_accepts, fun hs => ?_⟩
  obtain ⟨G, -, hG, hb⟩ := rounds_bad_reachable
  exact hs G hG hb

end Rounds

end Trust
