import Mazurkiewicz.Induction.RWExample
import Mathlib.Data.Nat.Choose.Sum

/-!
# The reader/writer program: the Claim of ex:rw-fix and the counts

`induction-popl`, `concepts.tex`, ex:rw-fix (sec:fixpoint), the general part,
for the program `P^rw` (`Mono.rw`, `Induction/MonoExample.lean`) under SC. The
case `n = m = 2` (the six graphs) is in `Induction/RWExample.lean`
(`RW.rw_six_check`, `RW.rw_six`).

* The Claim: an execution `G` of `P^rw` is SC-consistent iff `co` orders the
  writes by their index and `f_G` is non-decreasing (`RW.rw_claim`). Direction
  (⇒): misordered writes give a 2-cycle `po;co`, a decreasing pair of reads a
  3-cycle `fr;rf;po` (`RW.execSC_not_badRW`, `sc_cycle3`). Direction (⇐): the
  rank `init ↦ (0,0)`, `wE j ↦ (2j+2, 0)`, `rE i ↦ (2·fsrc G i + 1, i)` (Lean
  indices, from `0`) increases
  strictly, in the lexicographic order, along every `po`, `rf`, `co`, `fr`
  edge, hence along `TransGen` of the SC relation (`RW.rank_lt`).
* A graph is determined by its `co` and `f_G`, here under SC
  (`RW.rw_eq_of_fsrc`).
* There are `binom(n+m, n)` reachable graphs with `n` reads and `m` writes
  (`RW.rw_count`).
* `|F^N(∅)| = 2^N − 1` (`RW.rw_iterate_ncard`); the iterates grow strictly
  (`RW.rw_iterate_ssubset`) and never stabilise (`RW.rw_not_stabilises`).

How the text is read here, and where the Lean statements are weaker or more
restricted than the paper's.

* Conventions as in `Induction/RWExample.lean`: threads `1`, `2` of the paper
  are `0`, `1`; the location `x` is `0`; `Tid`, `Loc`, `Val` are `ℕ`. Reads
  are numbered from `0`: the paper's `f_G(i)` is `fsrc G (i-1)`, with value `0`
  for `init` and `j` for the write `w_j`; writes are numbered from `0` too, so
  the paper's `w_j` is the event `⟨0, j-1, W(0,1)⟩` (`RW.wE (j-1)`).
* The Claim is stated for well-formed executions of `P^rw` (`G.Wf`,
  `rw.Exec G`); "every read reads from some source" is part of `G.Wf`
  (`rf_read`). "`co` orders the writes by index" is the equation
  `G.co 0 = [wE 0, …, wE (m-1)]` (the paper's `w_1, …, w_m`; `init`, the
  paper's `w_0`, is first by the definition of the coherence relation and is
  not in the list); `co` on the other locations is empty by
  well-formedness and is not restated.
* Determination: the paper states it before assuming SC, for any graph of
  `P^rw` with a given `co` and `f_G`. Here it is proved for SC-consistent
  executions (`ExecSC rw G`), since it uses the Claim to know `co`. For two such
  graphs with the same numbers of reads and writes and the same `f_G`, the
  graphs are equal as Lean structures (initial memory, events, `rf`, `co`).
* The count: the graphs counted are the reachable graphs under SC
  (`GReach rw SC`, equivalently `ExecSC rw`) with `n` events of thread `1`
  and `m` of thread `0`, not full executions (`P^rw` never stops). The proof
  does not go through terms: `fvec` is a bijection from these graphs onto the
  non-decreasing lists of length `n` with entries `≤ m` (`RW.fvec_image`,
  injectivity by `RW.rw_eq_of_fsrc`); the inverse builds the graph directly
  (`RW.mkG`). The lists are counted by Pascal's rule (`RW.monoList`,
  `RW.monoList_length`).
* `|F^N(∅)| = 2^N − 1` is `Set.ncard` of the `N`-th iterate of `stepF rw SC`
  (`F^N(∅)` is the set of reachable graphs of size at most `N`,
  `stepF_iterate`); `2^N − 1` is truncated subtraction (no truncation occurs,
  `2^N ≥ 1`). The graphs are counted through the pairs `(m, f_G)`
  (`RW.pairList`).
* Non-stabilisation is `¬ ∃ n, F^{n+1}(∅) = F^n(∅)`, from `stabilises_iff`
  and `RW.rw_greach_infinite`.
-/

namespace Trust

namespace RW

open Mono

/-! ### Events of `P^rw` -/

/-- The write of thread `0` with index `j` (the paper's `w_{j+1}`). -/
abbrev wE (j : ℕ) : TEv := ⟨0, j, .write 0 1⟩

/-- The read of thread `1` with index `i`. -/
abbrev rE (i : ℕ) : TEv := ⟨1, i, .read 0⟩

/-- The source with source index `k` (`srcIdx` inverted): `init` for `0`, the
write of index `j` for `j + 1`. -/
def srcOf : ℕ → Ev
  | 0 => .init
  | j + 1 => .th (wE j)

theorem srcIdx_srcOf (k : ℕ) : srcIdx (some (srcOf k)) = k := by
  cases k <;> rfl

/-- The coherence order of the Claim: the writes `wE 0, …, wE (m-1)` (the
paper's `w_1, …, w_m`) in the order of their indices. -/
def coList (m : ℕ) : List TEv := (List.range m).map wE

theorem mem_coList {m : ℕ} {e : TEv} : e ∈ coList m ↔ ∃ j < m, e = wE j := by
  unfold coList
  rw [List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.mp hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, List.mem_range.mpr hj, rfl⟩

theorem wE_mem_coList {m j : ℕ} : wE j ∈ coList m ↔ j < m := by
  rw [mem_coList]
  constructor
  · rintro ⟨j', hj', h⟩
    cases h
    exact hj'
  · exact fun h => ⟨j, h, rfl⟩

theorem coList_nodup (m : ℕ) : (coList m).Nodup :=
  List.Nodup.map (fun _ _ h => congrArg TEv.idx h) List.nodup_range

theorem idxOf_coList {m j : ℕ} (hj : j < m) : (coList m).idxOf (wE j) = j := by
  have hl : j < (coList m).length := by simp [coList, hj]
  have h := (coList_nodup m).idxOf_getElem j hl
  have hg : (coList m)[j] = wE j := by simp [coList]
  rw [hg] at h
  exact h

theorem before_coList {m a b : ℕ} :
    (coList m).Before (wE a) (wE b) ↔ a < m ∧ b < m ∧ a < b := by
  constructor
  · rintro ⟨ha, hb, hlt⟩
    have ha' := wE_mem_coList.mp ha
    have hb' := wE_mem_coList.mp hb
    rw [idxOf_coList ha', idxOf_coList hb'] at hlt
    exact ⟨ha', hb', hlt⟩
  · rintro ⟨ha, hb, hlt⟩
    refine ⟨wE_mem_coList.mpr ha, wE_mem_coList.mpr hb, ?_⟩
    rw [idxOf_coList ha, idxOf_coList hb]
    exact hlt

theorem eq_wE {e : TEv} (h1 : e.tid = 0) (h2 : e.act = .write 0 1) : e = wE e.idx := by
  obtain ⟨t, i, a⟩ := e
  simp only at h1 h2
  subst h1 h2
  rfl

theorem eq_rE {e : TEv} (h1 : e.tid = 1) (h2 : e.act = .read 0) : e = rE e.idx := by
  obtain ⟨t, i, a⟩ := e
  simp only at h1 h2
  subst h1 h2
  rfl

section Exec

variable {G : Graph}

/-- The events of an execution of `P^rw`: the writes `wE j`, `j < cnt 0`, and
the reads `rE i`, `i < cnt 1` (Lean indices, from `0`). -/
theorem mem_events_iff (hW : G.Wf) (hE : rw.Exec G) {e : TEv} :
    e ∈ G.events ↔ (∃ j < G.cnt 0, e = wE j) ∨ (∃ i < G.cnt 1, e = rE i) := by
  constructor
  · intro he
    have hlt := hW.idx_lt_cnt he
    rcases act_of_exec (fun _ _ => rfl) hE he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1] at hlt
      exact Or.inl ⟨e.idx, hlt, eq_wE h1 h2⟩
    · rw [h1] at hlt
      exact Or.inr ⟨e.idx, hlt, eq_rE h1 h2⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
    · obtain ⟨e, he, ht, hi⟩ := (hW.exists_idx_iff 0 j).mpr hj
      rcases act_of_exec (fun _ _ => rfl) hE he with ⟨-, h2⟩ | ⟨h1, -⟩
      · have h3 : e = wE j := by
          have := eq_wE ht h2
          rw [hi] at this
          exact this
        rw [h3] at he
        exact he
      · rw [ht] at h1
        exact absurd h1 (by decide)
    · obtain ⟨e, he, ht, hi'⟩ := (hW.exists_idx_iff 1 i).mpr hi
      rcases act_of_exec (fun _ _ => rfl) hE he with ⟨h1, -⟩ | ⟨-, h2⟩
      · rw [ht] at h1
        exact absurd h1 (by decide)
      · have h3 : e = rE i := by
          have := eq_rE ht h2
          rw [hi'] at this
          exact this
        rw [h3] at he
        exact he

/-- The source of the read `rE i` is `srcOf (fsrc G i)`, and
`fsrc G i ≤ cnt 0`. -/
theorem rf_rE (hW : G.Wf) (hE : rw.Exec G) {i : ℕ} (hi : i < G.cnt 1) :
    G.rf (rE i) = some (srcOf (fsrc G i)) ∧ fsrc G i ≤ G.cnt 0 := by
  have hr : rE i ∈ G.events := (mem_events_iff hW hE).mpr (Or.inr ⟨i, hi, rfl⟩)
  obtain ⟨w, hw, hwr⟩ := hW.rf_read _ hr 0 rfl
  have hf : fsrc G i = srcIdx (some w) := by
    change srcIdx (G.rf (rE i)) = _
    rw [hw]
  cases w with
  | init =>
    rw [hf]
    exact ⟨hw, Nat.zero_le _⟩
  | th e =>
    obtain ⟨he, v, hv⟩ := hwr
    rcases (mem_events_iff hW hE).mp he with ⟨j, hj, rfl⟩ | ⟨i', -, rfl⟩
    · rw [hf]
      exact ⟨hw, hj⟩
    · cases hv

/-- Only the location `0` has thread writes. -/
theorem zero_of_mem_co (hW : G.Wf) (hE : rw.Exec G) {x : Loc} {e : TEv} (h : e ∈ G.co x) :
    x = 0 := by
  obtain ⟨hev, v, hv⟩ := (hW.co_mem x e).mp h
  rcases (mem_events_iff hW hE).mp hev with ⟨j, -, rfl⟩ | ⟨i, -, rfl⟩
  · exact (Act.write.inj hv).1.symm
  · cases hv

theorem co_ne_zero (hW : G.Wf) (hE : rw.Exec G) {x : Loc} (hx : x ≠ 0) : G.co x = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ he => hx (zero_of_mem_co hW hE he)

theorem co_zero_mem (hW : G.Wf) (hE : rw.Exec G) {e : TEv} :
    e ∈ G.co 0 ↔ e ∈ coList (G.cnt 0) := by
  rw [hW.co_mem, mem_coList]
  constructor
  · rintro ⟨he, v, hv⟩
    rcases (mem_events_iff hW hE).mp he with h | ⟨i, -, rfl⟩
    · exact h
    · cases hv
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(mem_events_iff hW hE).mpr (Or.inl ⟨j, hj, rfl⟩), 1, rfl⟩

/-- `rf` is `none` outside the reads `r_i`, `i < cnt 1`. -/
theorem rf_eq_none (hW : G.Wf) (hE : rw.Exec G) {e : TEv} (h : ¬ ∃ i < G.cnt 1, e = rE i) :
    G.rf e = none := by
  apply hW.rf_none
  by_cases he : e ∈ G.events
  · right
    rcases (mem_events_iff hW hE).mp he with ⟨j, -, rfl⟩ | hr
    · trivial
    · exact absurd hr h
  · exact Or.inl he

/-! ### The Claim, direction (⇒) -/

/-- Claim (⇒), coherence: under SC, `co` orders the writes by index (a
misordered pair is a `po;co` 2-cycle). -/
theorem co_eq_of_cons (hW : G.Wf) (hE : rw.Exec G) (hc : SC.cons G) :
    G.co 0 = coList (G.cnt 0) := by
  have hc' : Maz.Acyclic G.scStep := hc
  have hnd := hW.co_nodup 0
  have hpw : (G.co 0).Pairwise (fun a b : TEv => a.idx < b.idx) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have ha := List.getElem_mem hi
    have hb := List.getElem_mem hj
    have hbef : (G.co 0).Before (G.co 0)[i] (G.co 0)[j] :=
      ⟨ha, hb, by rw [hnd.idxOf_getElem, hnd.idxOf_getElem]; exact hij⟩
    obtain ⟨ja, hja, hae⟩ := mem_coList.mp ((co_zero_mem hW hE).mp ha)
    obtain ⟨jb, hjb, hbe⟩ := mem_coList.mp ((co_zero_mem hW hE).mp hb)
    rw [hae, hbe] at hbef ⊢
    change ja < jb
    by_contra hge
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt | heq
    · have h1 : G.scStep (.th (wE ja)) (.th (wE jb)) := Or.inr (Or.inr (Or.inl ⟨0, hbef⟩))
      have h2 : G.scStep (.th (wE jb)) (.th (wE ja)) :=
        Or.inl ⟨(mem_events_iff hW hE).mpr (Or.inl ⟨jb, hjb, rfl⟩),
          (mem_events_iff hW hE).mpr (Or.inl ⟨ja, hja, rfl⟩), rfl, hlt⟩
      exact hc' _ (Relation.TransGen.tail (Relation.TransGen.single h1) h2)
    · subst heq
      exact List.Before.irrefl _ _ hbef
  have hpw' : (coList (G.cnt 0)).Pairwise (fun a b : TEv => a.idx < b.idx) := by
    unfold coList
    exact List.pairwise_map.mpr List.pairwise_lt_range
  have hanti : Std.Antisymm (fun a b : TEv => a.idx < b.idx) :=
    ⟨fun _ _ h1 h2 => absurd (h1.trans h2) (lt_irrefl _)⟩
  have hirr : Std.Irrefl (fun a b : TEv => a.idx < b.idx) := ⟨fun _ h => lt_irrefl _ h⟩
  exact @List.Pairwise.eq_of_mem_iff _ _ hanti hirr _ _ hpw hpw' (fun _ => co_zero_mem hW hE)

/-- Claim (⇒), reads: under SC, `f_G` is non-decreasing (a decreasing pair is
a `fr;rf;po` 3-cycle, `execSC_not_badRW`). -/
theorem fsrc_mono_of_cons (hW : G.Wf) (hE : rw.Exec G) (hc : SC.cons G) :
    ∀ i i', i ≤ i' → i' < G.cnt 1 → fsrc G i ≤ fsrc G i' := by
  intro i i' hii' hi'
  by_contra hlt'
  have hlt : fsrc G i' < fsrc G i := Nat.lt_of_not_le hlt'
  have hi : i < G.cnt 1 := Nat.lt_of_le_of_lt hii' hi'
  have hne : i < i' := Nat.lt_of_le_of_ne hii' (fun h => by subst h; omega)
  obtain ⟨hrf, hle⟩ := rf_rE hW hE hi
  obtain ⟨hrf', -⟩ := rf_rE hW hE hi'
  have hco := co_eq_of_cons hW hE hc
  obtain ⟨a, ha⟩ : ∃ a, fsrc G i = a + 1 := ⟨fsrc G i - 1, by omega⟩
  apply execSC_not_badRW ⟨hW, hE, hc⟩
  refine ⟨rE i, (mem_events_iff hW hE).mpr (Or.inr ⟨i, hi, rfl⟩),
    rE i', (mem_events_iff hW hE).mpr (Or.inr ⟨i', hi', rfl⟩), rfl, rfl, trivial, trivial, hne,
    srcOf (fsrc G i), srcOf (fsrc G i'), hrf, hrf', ?_⟩
  rw [ha]
  cases hk : fsrc G i' with
  | zero =>
    change G.coRel .init (.th (wE a))
    exact ⟨0, by rw [hco]; exact wE_mem_coList.mpr (by omega)⟩
  | succ b =>
    change G.coRel (.th (wE b)) (.th (wE a))
    exact ⟨0, by rw [hco]; exact before_coList.mpr ⟨by omega, by omega, by omega⟩⟩

/-! ### The Claim, direction (⇐): a lexicographic rank -/

/-- The rank of the (⇐) direction: `init ↦ (0,0)`, write `j ↦ (2j+2, 0)`,
read `i ↦ (2 f_G(i) + 1, i)`. -/
def rank (G : Graph) : Ev → ℕ × ℕ
  | .init => (0, 0)
  | .th e => if e.tid = 0 then (2 * e.idx + 2, 0) else (2 * fsrc G e.idx + 1, e.idx)

/-- The strict lexicographic order on `ℕ × ℕ`. -/
def lexLt (p q : ℕ × ℕ) : Prop := p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

theorem lexLt_trans {p q s : ℕ × ℕ} (h1 : lexLt p q) (h2 : lexLt q s) : lexLt p s := by
  unfold lexLt at *
  omega

theorem lexLt_irrefl (p : ℕ × ℕ) : ¬ lexLt p p := by
  unfold lexLt
  omega

theorem lexLt_of_transGen {r : Ev → Ev → Prop} {f : Ev → ℕ × ℕ}
    (hf : ∀ a b, r a b → lexLt (f a) (f b)) {a b : Ev} (h : Relation.TransGen r a b) :
    lexLt (f a) (f b) := by
  induction h with
  | single h => exact hf _ _ h
  | tail _ h ih => exact lexLt_trans ih (hf _ _ h)

theorem rank_wE (G : Graph) (j : ℕ) : rank G (.th (wE j)) = (2 * j + 2, 0) := by
  simp [rank]

theorem rank_rE (G : Graph) (i : ℕ) : rank G (.th (rE i)) = (2 * fsrc G i + 1, i) := by
  simp [rank]

/-- The rank increases strictly along every edge of the SC relation. -/
theorem rank_lt (hW : G.Wf) (hE : rw.Exec G) (hco : G.co 0 = coList (G.cnt 0))
    (hmono : ∀ i i', i ≤ i' → i' < G.cnt 1 → fsrc G i ≤ fsrc G i') {a b : Ev}
    (h : G.scStep a b) : lexLt (rank G a) (rank G b) := by
  rcases h with hpo | hrf | hcoR | hfr
  · rcases a with _ | e <;> rcases b with _ | e'
    · exact (hpo : False).elim
    · have he : e' ∈ G.events := hpo
      rcases (mem_events_iff hW hE).mp he with ⟨j, -, rfl⟩ | ⟨i, -, rfl⟩
      · rw [rank_wE]
        left
        change 0 < 2 * j + 2
        omega
      · rw [rank_rE]
        left
        change 0 < 2 * fsrc G i + 1
        omega
    · exact (hpo : False).elim
    · obtain ⟨he, he', ht, hlt⟩ :=
        (hpo : e ∈ G.events ∧ e' ∈ G.events ∧ e.tid = e'.tid ∧ e.idx < e'.idx)
      rcases (mem_events_iff hW hE).mp he with ⟨j, -, rfl⟩ | ⟨i, -, rfl⟩ <;>
        rcases (mem_events_iff hW hE).mp he' with ⟨j', -, rfl⟩ | ⟨i', hi', rfl⟩
      · rw [rank_wE, rank_wE]
        left
        have : j < j' := hlt
        change 2 * j + 2 < 2 * j' + 2
        omega
      · exact absurd ht (by simp)
      · exact absurd ht (by simp)
      · rw [rank_rE, rank_rE]
        have hlt' : i < i' := hlt
        have := hmono i i' hlt'.le hi'
        change 2 * fsrc G i + 1 < 2 * fsrc G i' + 1 ∨
          (2 * fsrc G i + 1 = 2 * fsrc G i' + 1 ∧ i < i')
        omega
  · obtain ⟨e, rfl, he, hrfe⟩ := hrf
    rcases (mem_events_iff hW hE).mp he with ⟨j, -, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [hW.rf_none (wE j) (Or.inr trivial)] at hrfe
      cases hrfe
    · rw [(rf_rE hW hE hi).1] at hrfe
      cases hrfe
      rw [rank_rE]
      generalize fsrc G i = k
      cases k with
      | zero =>
        left
        change 0 < 2 * 0 + 1
        omega
      | succ k =>
        change lexLt (rank G (.th (wE k))) _
        rw [rank_wE]
        left
        change 2 * k + 2 < 2 * (k + 1) + 1
        omega
  · rcases a with _ | e <;> rcases b with _ | e'
    · exact (hcoR : False).elim
    · obtain ⟨x, hx⟩ := (hcoR : ∃ x, e' ∈ G.co x)
      obtain rfl := zero_of_mem_co hW hE hx
      rw [hco] at hx
      obtain ⟨j, -, rfl⟩ := mem_coList.mp hx
      rw [rank_wE]
      left
      change 0 < 2 * j + 2
      omega
    · exact (hcoR : False).elim
    · obtain ⟨x, hx⟩ := (hcoR : ∃ x, (G.co x).Before e e')
      obtain rfl := zero_of_mem_co hW hE hx.1
      rw [hco] at hx
      obtain ⟨j, -, rfl⟩ := mem_coList.mp hx.1
      obtain ⟨j', -, rfl⟩ := mem_coList.mp hx.2.1
      have := (before_coList.mp hx).2.2
      rw [rank_wE, rank_wE]
      left
      change 2 * j + 2 < 2 * j' + 2
      omega
  · obtain ⟨e, e', x, rfl, rfl, he, hact, he', hsrc⟩ := hfr
    obtain rfl := zero_of_mem_co hW hE he'
    rcases (mem_events_iff hW hE).mp he with ⟨j, -, rfl⟩ | ⟨i, hi, rfl⟩
    · cases hact
    · rw [hco] at he' hsrc
      obtain ⟨b, -, rfl⟩ := mem_coList.mp he'
      have hf : fsrc G i ≤ b := by
        rcases hsrc with h | ⟨e'', h, hbef⟩
        · change srcIdx (G.rf (rE i)) ≤ b
          rw [h]
          exact Nat.zero_le _
        · obtain ⟨a, -, rfl⟩ := mem_coList.mp hbef.1
          have := (before_coList.mp hbef).2.2
          change srcIdx (G.rf (rE i)) ≤ b
          rw [h]
          change a + 1 ≤ b
          omega
      rw [rank_rE, rank_wE]
      left
      change 2 * fsrc G i + 1 < 2 * b + 2
      omega

end Exec

/-! ### The Claim -/

/-- ex:rw-fix, the Claim: an execution `G` of `P^rw` is SC-consistent iff `co`
orders the writes by index and `f_G` is non-decreasing. -/
theorem rw_claim {G : Graph} (hW : G.Wf) (hE : rw.Exec G) :
    SC.cons G ↔
      G.co 0 = (List.range (G.cnt 0)).map (fun j => (⟨0, j, .write 0 1⟩ : TEv)) ∧
        ∀ i i', i ≤ i' → i' < G.cnt 1 → fsrc G i ≤ fsrc G i' := by
  constructor
  · intro hc
    exact ⟨co_eq_of_cons hW hE hc, fsrc_mono_of_cons hW hE hc⟩
  · rintro ⟨hco, hmono⟩
    change Maz.Acyclic G.scStep
    intro a h
    exact lexLt_irrefl _ (lexLt_of_transGen (fun _ _ hab => rank_lt hW hE hco hmono hab) h)

/-! ### Determination -/

/-- ex:rw-fix: a graph of `Exec_SC(P^rw)` is determined by its numbers of
reads and writes (hence `co`, by the Claim) and `f_G`. -/
theorem rw_eq_of_fsrc {G G' : Graph} (hG : ExecSC rw G) (hG' : ExecSC rw G')
    (h0 : G.cnt 0 = G'.cnt 0) (h1 : G.cnt 1 = G'.cnt 1)
    (hf : ∀ i < G.cnt 1, fsrc G i = fsrc G' i) : G = G' := by
  obtain ⟨hW, hE, hc⟩ := hG
  obtain ⟨hW', hE', hc'⟩ := hG'
  apply Graph.ext
  · exact hE.1.trans hE'.1.symm
  · ext e
    rw [mem_events_iff hW hE, mem_events_iff hW' hE', h0, h1]
  · funext e
    by_cases hr : ∃ i < G.cnt 1, e = rE i
    · obtain ⟨i, hi, rfl⟩ := hr
      rw [(rf_rE hW hE hi).1, (rf_rE hW' hE' (h1 ▸ hi)).1, hf i hi]
    · have hr' : ¬ ∃ i < G'.cnt 1, e = rE i := by rwa [← h1]
      rw [rf_eq_none hW hE hr, rf_eq_none hW' hE' hr']
  · funext x
    by_cases hx : x = 0
    · subst hx
      rw [co_eq_of_cons hW hE hc, co_eq_of_cons hW' hE' hc', h0]
    · rw [co_ne_zero hW hE hx, co_ne_zero hW' hE' hx]

/-! ### Non-decreasing vectors and the graph of a vector -/

/-- `l` is a non-decreasing list of length `n` with entries at most `m`. -/
def MonoVec (n m : ℕ) (l : List ℕ) : Prop :=
  l.length = n ∧ l.Pairwise (· ≤ ·) ∧ ∀ x ∈ l, x ≤ m

theorem getD_eq (l : List ℕ) {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

theorem fvec_length (G : Graph) : (fvec G).length = G.cnt 1 := by
  simp [fvec]

theorem fvec_getD (G : Graph) {i : ℕ} (hi : i < G.cnt 1) : (fvec G).getD i 0 = fsrc G i := by
  rw [getD_eq _ (by rw [fvec_length]; exact hi)]
  simp [fvec]

/-- The vector of an execution is non-decreasing with entries `≤ cnt 0`. -/
theorem fvec_monoVec {G : Graph} (hG : ExecSC rw G) : MonoVec (G.cnt 1) (G.cnt 0) (fvec G) := by
  obtain ⟨hW, hE, hc⟩ := hG
  refine ⟨fvec_length G, ?_, ?_⟩
  · unfold fvec
    rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
    intro a b _ hb hab
    exact fsrc_mono_of_cons hW hE hc a b (Nat.le_of_lt hab) (List.mem_range.mp hb)
  · intro x hx
    unfold fvec at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (rf_rE hW hE (List.mem_range.mp hi)).2

/-- The graph with `m` writes and the reads of the vector `l`: the read `r_i`
reads from `srcOf l[i]`. -/
def mkG (m : ℕ) (l : List ℕ) : Graph where
  mem := rw.mem
  events := (Finset.range m).image wE ∪ (Finset.range l.length).image rE
  rf := fun e =>
    if e.tid = 1 ∧ e.act = .read 0 ∧ e.idx < l.length then some (srcOf (l.getD e.idx 0)) else none
  co := fun x => if x = 0 then coList m else []

theorem mem_mkG {m : ℕ} {l : List ℕ} {e : TEv} :
    e ∈ (mkG m l).events ↔ (∃ j < m, e = wE j) ∨ (∃ i < l.length, e = rE i) := by
  change e ∈ (Finset.range m).image wE ∪ (Finset.range l.length).image rE ↔ _
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨j, Finset.mem_range.mp hj, rfl⟩
    · exact Or.inr ⟨i, Finset.mem_range.mp hi, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · exact Or.inr ⟨i, Finset.mem_range.mpr hi, rfl⟩

theorem mkG_rf_rE {m : ℕ} {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    (mkG m l).rf (rE i) = some (srcOf (l.getD i 0)) := by
  change (if (1 : ℕ) = 1 ∧ Act.read 0 = Act.read 0 ∧ i < l.length then
    some (srcOf (l.getD i 0)) else none) = _
  exact ite_eq_left_of_eq_true _ _ (eq_true ⟨rfl, rfl, hi⟩)

theorem mkG_wf {n m : ℕ} {l : List ℕ} (hv : MonoVec n m l) : (mkG m l).Wf where
  idx_inj := by
    intro e he e' he' ht hi
    rcases mem_mkG.mp he with ⟨j, -, rfl⟩ | ⟨i, -, rfl⟩ <;>
      rcases mem_mkG.mp he' with ⟨j', -, rfl⟩ | ⟨i', -, rfl⟩
    · have : j = j' := hi
      subst this
      rfl
    · exact absurd ht (by simp)
    · exact absurd ht (by simp)
    · have : i = i' := hi
      subst this
      rfl
  idx_contig := by
    intro e he i hi
    rcases mem_mkG.mp he with ⟨j, hj, rfl⟩ | ⟨i', hi', rfl⟩
    · have : i < j := hi
      exact ⟨wE i, mem_mkG.mpr (Or.inl ⟨i, by omega, rfl⟩), rfl, rfl⟩
    · have : i < i' := hi
      exact ⟨rE i, mem_mkG.mpr (Or.inr ⟨i, by omega, rfl⟩), rfl, rfl⟩
  rf_read := by
    intro e he x hx
    rcases mem_mkG.mp he with ⟨j, -, rfl⟩ | ⟨i, hi, rfl⟩
    · cases hx
    · cases hx
      refine ⟨_, mkG_rf_rE hi, ?_⟩
      have hle : l.getD i 0 ≤ m := by
        rw [getD_eq l hi]
        exact hv.2.2 _ (List.getElem_mem hi)
      generalize l.getD i 0 = k at hle
      cases k with
      | zero => trivial
      | succ k => exact ⟨mem_mkG.mpr (Or.inl ⟨k, by omega, rfl⟩), 1, rfl⟩
  rf_none := by
    intro e h
    change (if e.tid = 1 ∧ e.act = .read 0 ∧ e.idx < l.length then
      some (srcOf (l.getD e.idx 0)) else none) = none
    refine ite_eq_right_of_eq_false _ _ (eq_false ?_)
    rintro ⟨ht, ha, hi⟩
    rcases h with h | h
    · exact h (mem_mkG.mpr (Or.inr ⟨e.idx, hi, eq_rE ht ha⟩))
    · rw [TEv.IsWrite, ha] at h
      exact h
  co_mem := by
    intro x e
    by_cases hx : x = 0
    · subst hx
      change e ∈ (if (0 : ℕ) = 0 then coList m else []) ↔ _
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), mem_coList]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨mem_mkG.mpr (Or.inl ⟨j, hj, rfl⟩), 1, rfl⟩
      · rintro ⟨he, v, hv⟩
        rcases mem_mkG.mp he with h | ⟨i, -, rfl⟩
        · exact h
        · cases hv
    · change e ∈ (if x = 0 then coList m else []) ↔ _
      rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]
      constructor
      · intro h
        cases h
      · rintro ⟨he, v, hv⟩
        rcases mem_mkG.mp he with ⟨j, -, rfl⟩ | ⟨i, -, rfl⟩
        · exact absurd (Act.write.inj hv).1.symm hx
        · cases hv
  co_nodup := by
    intro x
    change (if x = 0 then coList m else []).Nodup
    split
    · exact coList_nodup m
    · exact List.nodup_nil

theorem mkG_exec (m : ℕ) (l : List ℕ) : rw.Exec (mkG m l) := by
  refine ⟨rfl, fun e he => ?_⟩
  rcases mem_mkG.mp he with ⟨j, -, rfl⟩ | ⟨i, -, rfl⟩ <;> rfl

/-- The number of events of a thread of a well-formed graph, from its indices. -/
theorem cnt_eq_of {G : Graph} (hW : G.Wf) {t n : ℕ}
    (h : ∀ i, (∃ e ∈ G.events, e.tid = t ∧ e.idx = i) ↔ i < n) : G.cnt t = n := by
  have key : ∀ i, i < G.cnt t ↔ i < n := fun i => (hW.exists_idx_iff t i).symm.trans (h i)
  rcases Nat.lt_trichotomy (G.cnt t) n with hlt | heq | hgt
  · exact absurd ((key _).mpr hlt) (Nat.lt_irrefl _)
  · exact heq
  · exact absurd ((key _).mp hgt) (Nat.lt_irrefl _)

theorem mkG_cnt0 {n m : ℕ} {l : List ℕ} (hv : MonoVec n m l) : (mkG m l).cnt 0 = m := by
  apply cnt_eq_of (mkG_wf hv)
  intro i
  constructor
  · rintro ⟨e, he, ht, hi⟩
    rcases mem_mkG.mp he with ⟨j, hj, rfl⟩ | ⟨i', -, rfl⟩
    · have : j = i := hi
      omega
    · exact absurd ht (by simp)
  · intro hi
    exact ⟨wE i, mem_mkG.mpr (Or.inl ⟨i, hi, rfl⟩), rfl, rfl⟩

theorem mkG_cnt1 {n m : ℕ} {l : List ℕ} (hv : MonoVec n m l) : (mkG m l).cnt 1 = l.length := by
  apply cnt_eq_of (mkG_wf hv)
  intro i
  constructor
  · rintro ⟨e, he, ht, hi⟩
    rcases mem_mkG.mp he with ⟨j, -, rfl⟩ | ⟨i', hi', rfl⟩
    · exact absurd ht (by simp)
    · have : i' = i := hi
      omega
  · intro hi
    exact ⟨rE i, mem_mkG.mpr (Or.inr ⟨i, hi, rfl⟩), rfl, rfl⟩

theorem mkG_fsrc {m : ℕ} {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    fsrc (mkG m l) i = l.getD i 0 := by
  change srcIdx ((mkG m l).rf (rE i)) = _
  rw [mkG_rf_rE hi, srcIdx_srcOf]

theorem mkG_fvec {n m : ℕ} {l : List ℕ} (hv : MonoVec n m l) : fvec (mkG m l) = l := by
  unfold fvec
  rw [mkG_cnt1 hv]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_map, List.getElem_range, mkG_fsrc h2, getD_eq l h2]

theorem mkG_execSC {n m : ℕ} {l : List ℕ} (hv : MonoVec n m l) : ExecSC rw (mkG m l) := by
  have hW := mkG_wf hv
  have hE := mkG_exec m l
  refine ⟨hW, hE, (rw_claim hW hE).mpr ⟨?_, ?_⟩⟩
  · change (if (0 : ℕ) = 0 then coList m else []) = _
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), mkG_cnt0 hv]
    rfl
  · intro i i' hii' hi'
    rw [mkG_cnt1 hv] at hi'
    have hi : i < l.length := Nat.lt_of_le_of_lt hii' hi'
    rw [mkG_fsrc hi, mkG_fsrc hi', getD_eq l hi, getD_eq l hi']
    rcases Nat.lt_or_eq_of_le hii' with hlt | heq
    · exact List.pairwise_iff_getElem.mp hv.2.1 i i' hi hi' hlt
    · subst heq
      exact le_refl _

/-- Every graph of `Exec_SC(P^rw)` is the graph of its vector. -/
theorem eq_mkG {G : Graph} (hG : ExecSC rw G) : G = mkG (G.cnt 0) (fvec G) := by
  have hv := fvec_monoVec hG
  have hG' := mkG_execSC hv
  refine rw_eq_of_fsrc hG hG' (mkG_cnt0 hv).symm (by rw [mkG_cnt1 hv, fvec_length]) ?_
  intro i hi
  rw [mkG_fsrc (by rw [fvec_length]; exact hi), fvec_getD G hi]

/-! ### Counting non-decreasing vectors -/

/-- The non-decreasing lists of length `n` with entries at most `m`, by
Pascal's rule: those starting with `0`, and those with all entries `≥ 1`. -/
def monoList : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n + 1, 0 => (monoList n 0).map (0 :: ·)
  | n + 1, m + 1 =>
    (monoList n (m + 1)).map (0 :: ·) ++ (monoList (n + 1) m).map (List.map (· + 1))
termination_by n m => (n, m)

theorem monoVec_cons {n m a : ℕ} {l : List ℕ} :
    MonoVec (n + 1) m (a :: l) ↔ a ≤ m ∧ (∀ x ∈ l, a ≤ x) ∧ MonoVec n m l := by
  constructor
  · rintro ⟨hlen, hpw, hb⟩
    rw [List.pairwise_cons] at hpw
    exact ⟨hb a List.mem_cons_self, hpw.1, by simpa using hlen, hpw.2,
      fun x hx => hb x (List.mem_cons_of_mem _ hx)⟩
  · rintro ⟨ha, hax, hlen, hpw, hb⟩
    refine ⟨by simp [hlen], List.pairwise_cons.mpr ⟨hax, hpw⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hb x hx

theorem monoVec_map_succ {k m : ℕ} {l : List ℕ} (h : MonoVec k m l) :
    MonoVec k (m + 1) (l.map (· + 1)) := by
  refine ⟨by simp [h.1], List.pairwise_map.mpr (h.2.1.imp (fun h => by omega)), ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have := h.2.2 y hy
  omega

theorem monoVec_map_pred {k m : ℕ} {l : List ℕ} (h : MonoVec k (m + 1) l) :
    MonoVec k m (l.map (· - 1)) := by
  refine ⟨by simp [h.1], List.pairwise_map.mpr (h.2.1.imp (fun h => by omega)), ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  have := h.2.2 y hy
  omega

theorem mem_monoList (n : ℕ) : ∀ m l, l ∈ monoList n m ↔ MonoVec n m l := by
  induction n with
  | zero =>
    intro m l
    rw [monoList, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨rfl, List.Pairwise.nil, by simp⟩
    · rintro ⟨h, -, -⟩
      exact List.eq_nil_of_length_eq_zero h
  | succ n ih =>
    intro m
    induction m with
    | zero =>
      intro l
      rw [monoList, List.mem_map]
      constructor
      · rintro ⟨l', hl', rfl⟩
        exact monoVec_cons.mpr ⟨le_refl 0, fun x _ => Nat.zero_le x, (ih 0 l').mp hl'⟩
      · intro hv
        cases l with
        | nil => exact absurd hv.1 (by simp)
        | cons a l' =>
          obtain ⟨ha, -, hv'⟩ := monoVec_cons.mp hv
          have : a = 0 := by omega
          subst this
          exact ⟨l', (ih 0 l').mpr hv', rfl⟩
    | succ m ihm =>
      intro l
      rw [monoList, List.mem_append, List.mem_map, List.mem_map]
      constructor
      · rintro (⟨l', hl', rfl⟩ | ⟨l', hl', rfl⟩)
        · exact monoVec_cons.mpr ⟨Nat.zero_le _, fun x _ => Nat.zero_le x, (ih (m + 1) l').mp hl'⟩
        · exact monoVec_map_succ ((ihm l').mp hl')
      · intro hv
        cases l with
        | nil => exact absurd hv.1 (by simp)
        | cons a l' =>
          by_cases ha : a = 0
          · subst ha
            exact Or.inl ⟨l', (ih (m + 1) l').mpr (monoVec_cons.mp hv).2.2, rfl⟩
          · have hpos : ∀ x ∈ a :: l', 1 ≤ x := by
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · omega
              · have := (monoVec_cons.mp hv).2.1 x hx
                omega
            refine Or.inr ⟨(a :: l').map (· - 1), (ihm _).mpr (monoVec_map_pred hv), ?_⟩
            rw [List.map_map]
            conv_rhs => rw [← List.map_id (a :: l')]
            apply List.map_congr_left
            intro x hx
            have := hpos x hx
            simp only [Function.comp_apply, id_eq]
            omega

theorem monoList_nodup (n : ℕ) : ∀ m, (monoList n m).Nodup := by
  induction n with
  | zero =>
    intro m
    rw [monoList]
    exact List.nodup_singleton _
  | succ n ih =>
    intro m
    induction m with
    | zero =>
      rw [monoList]
      exact (ih 0).map List.cons_injective
    | succ m ihm =>
      rw [monoList]
      refine List.nodup_append.mpr ⟨(ih (m + 1)).map List.cons_injective,
        ihm.map (List.map_injective_iff.mpr (fun a b h => by simpa using h)), ?_⟩
      intro a ha b hb hab
      obtain ⟨l1, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨l2, hl2, rfl⟩ := List.mem_map.mp hb
      have hlen := ((mem_monoList (n + 1) m l2).mp hl2).1
      cases l2 with
      | nil => exact absurd hlen (by simp)
      | cons c l2 =>
        simp at hab

theorem monoList_length (n : ℕ) : ∀ m, (monoList n m).length = (n + m).choose n := by
  induction n with
  | zero =>
    intro m
    simp [monoList]
  | succ n ih =>
    intro m
    induction m with
    | zero =>
      rw [monoList, List.length_map, ih 0]
      simp
    | succ m ihm =>
      rw [monoList, List.length_append, List.length_map, List.length_map, ih (m + 1), ihm,
        show n + 1 + (m + 1) = (n + m + 1) + 1 by omega, Nat.choose_succ_succ,
        show n + (m + 1) = n + m + 1 by omega, show n + 1 + m = n + m + 1 by omega]

theorem ncard_monoVec (n m : ℕ) : {l | MonoVec n m l}.ncard = (n + m).choose n := by
  have : {l | MonoVec n m l} = ↑(monoList n m).toFinset := by
    ext l
    rw [List.coe_toFinset]
    exact (mem_monoList n m l).symm
  rw [this, Set.ncard_coe_finset, List.toFinset_card_of_nodup (monoList_nodup n m),
    monoList_length]

/-! ### The count `binom(n+m, n)` -/

/-- The vectors of the reachable graphs with `n` reads and `m` writes are the
non-decreasing lists of length `n` with entries `≤ m`. -/
theorem fvec_image (n m : ℕ) :
    fvec '' {G | GReach rw SC G ∧ G.cnt 1 = n ∧ G.cnt 0 = m} = {l | MonoVec n m l} := by
  ext l
  constructor
  · rintro ⟨G, ⟨hr, h1, h0⟩, rfl⟩
    have := fvec_monoVec (greach_sc_iff.mp hr)
    rw [h1, h0] at this
    exact this
  · intro hl
    have hv : MonoVec n m l := hl
    exact ⟨mkG m l, ⟨greach_sc_iff.mpr (mkG_execSC hv), by rw [mkG_cnt1 hv, hv.1], mkG_cnt0 hv⟩,
      mkG_fvec hv⟩

/-- ex:rw-fix: there are `binom(n+m, n)` reachable graphs with `n` reads and
`m` writes. -/
theorem rw_count (n m : ℕ) :
    {G | GReach rw SC G ∧ G.cnt 1 = n ∧ G.cnt 0 = m}.ncard = (n + m).choose n := by
  have hinj : Set.InjOn fvec {G | GReach rw SC G ∧ G.cnt 1 = n ∧ G.cnt 0 = m} := by
    intro G hG G' hG' h
    obtain ⟨hr, -, h0⟩ := hG
    obtain ⟨hr', -, h0'⟩ := hG'
    calc G = mkG (G.cnt 0) (fvec G) := eq_mkG (greach_sc_iff.mp hr)
      _ = mkG (G'.cnt 0) (fvec G') := by rw [h0, h0', h]
      _ = G' := (eq_mkG (greach_sc_iff.mp hr')).symm
  rw [← hinj.ncard_image, fvec_image, ncard_monoVec]

/-! ### `|F^N(∅)| = 2^N − 1` -/

/-- The pairs `(m, l)` with `l` non-decreasing, entries `≤ m`, and
`m + |l| = s`. -/
def blk (s : ℕ) : List (ℕ × List ℕ) :=
  (List.range (s + 1)).flatMap (fun n => (monoList n (s - n)).map (fun l => (s - n, l)))

/-- The pairs `(m, l)` with `l` non-decreasing, entries `≤ m`, and
`m + |l| < N`. -/
def pairList (N : ℕ) : List (ℕ × List ℕ) := (List.range N).flatMap blk

theorem mem_blk {s : ℕ} {p : ℕ × List ℕ} :
    p ∈ blk s ↔ MonoVec p.2.length p.1 p.2 ∧ p.1 + p.2.length = s := by
  obtain ⟨m, l⟩ := p
  simp only [blk, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨n, hn, l', hl', he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
    have hv := (mem_monoList _ _ _).mp hl'
    refine ⟨?_, ?_⟩
    · change MonoVec l'.length (s - n) l'
      rw [hv.1]
      exact hv
    · change s - n + l'.length = s
      rw [hv.1]
      omega
  · rintro ⟨hv, hs⟩
    change MonoVec l.length m l at hv
    change m + l.length = s at hs
    have hm : s - l.length = m := by omega
    refine ⟨l.length, by omega, l, (mem_monoList _ _ _).mpr (by rw [hm]; exact hv), ?_⟩
    rw [hm]

theorem mem_pairList {N : ℕ} {p : ℕ × List ℕ} :
    p ∈ pairList N ↔ MonoVec p.2.length p.1 p.2 ∧ p.1 + p.2.length < N := by
  simp only [pairList, List.mem_flatMap, List.mem_range, mem_blk]
  constructor
  · rintro ⟨s, hs, hv, rfl⟩
    exact ⟨hv, hs⟩
  · rintro ⟨hv, h⟩
    exact ⟨_, h, hv, rfl⟩

theorem blk_nodup (s : ℕ) : (blk s).Nodup := by
  rw [blk, List.nodup_flatMap]
  refine ⟨fun n _ => (monoList_nodup n (s - n)).map (fun a b h => congrArg Prod.snd h), ?_⟩
  refine (List.nodup_range : List.Pairwise (· ≠ ·) _).imp ?_
  intro a b hab p hp1 hp2
  obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp hp1
  obtain ⟨l2, hl2, he⟩ := List.mem_map.mp hp2
  have h1 := ((mem_monoList _ _ _).mp hl1).1
  have h2 := ((mem_monoList _ _ _).mp hl2).1
  have : l2 = l1 := congrArg Prod.snd he
  subst this
  exact hab (h1.symm.trans h2)

theorem pairList_nodup (N : ℕ) : (pairList N).Nodup := by
  rw [pairList, List.nodup_flatMap]
  refine ⟨fun s _ => blk_nodup s, ?_⟩
  refine (List.nodup_range : List.Pairwise (· ≠ ·) _).imp ?_
  intro a b hab p hp1 hp2
  exact hab ((mem_blk.mp hp1).2.symm.trans (mem_blk.mp hp2).2)

theorem list_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.sum_range_succ, Finset.sum_range_succ, ih]

theorem blk_length (s : ℕ) : (blk s).length = 2 ^ s := by
  rw [blk, List.length_flatMap]
  have : (fun n => ((monoList n (s - n)).map (fun l => (s - n, l))).length) =
      fun n => if n ≤ s then s.choose n else (n + (s - n)).choose n := by
    funext n
    rw [List.length_map, monoList_length]
    split
    · rw [show n + (s - n) = s by omega]
    · rfl
  rw [this, List.map_congr_left (g := fun n => s.choose n)]
  · rw [list_sum_range, Nat.sum_range_choose]
  · intro n hn
    exact ite_eq_left_of_eq_true _ _ (eq_true (by have := List.mem_range.mp hn; omega))

theorem sum_two_pow (N : ℕ) : ((List.range N).map (fun s => 2 ^ s)).sum + 1 = 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.sum_range_succ, pow_succ]
    omega

theorem pairList_length (N : ℕ) : (pairList N).length + 1 = 2 ^ N := by
  rw [pairList, List.length_flatMap]
  have : (fun s => (blk s).length) = fun s => 2 ^ s := funext blk_length
  rw [this, sum_two_pow]

/-- ex:rw-fix: `|F^N(∅)| = 2^N − 1`. -/
theorem rw_iterate_ncard (N : ℕ) : ((stepF rw SC)^[N] ∅).ncard = 2 ^ N - 1 := by
  rw [stepF_iterate]
  have hinj : Set.InjOn (fun G : Graph => (G.cnt 0, fvec G))
      {G | GReach rw SC G ∧ G.size ≤ N} := by
    intro G hG G' hG' h
    have h1 : G.cnt 0 = G'.cnt 0 := congrArg Prod.fst h
    have h2 : fvec G = fvec G' := congrArg Prod.snd h
    calc G = mkG (G.cnt 0) (fvec G) := eq_mkG (greach_sc_iff.mp hG.1)
      _ = mkG (G'.cnt 0) (fvec G') := by rw [h1, h2]
      _ = G' := (eq_mkG (greach_sc_iff.mp hG'.1)).symm
  rw [← hinj.ncard_image]
  have himg : (fun G : Graph => (G.cnt 0, fvec G)) '' {G | GReach rw SC G ∧ G.size ≤ N} =
      ↑(pairList N).toFinset := by
    ext p
    rw [List.coe_toFinset]
    change _ ↔ p ∈ pairList N
    rw [mem_pairList]
    constructor
    · rintro ⟨G, ⟨hr, hs⟩, rfl⟩
      have hG := greach_sc_iff.mp hr
      have hv := fvec_monoVec hG
      change MonoVec (fvec G).length (G.cnt 0) (fvec G) ∧ G.cnt 0 + (fvec G).length < N
      rw [fvec_length]
      refine ⟨hv, ?_⟩
      unfold Graph.size at hs
      rw [rw_events_card hG] at hs
      omega
    · obtain ⟨m, l⟩ := p
      rintro ⟨hv, hlt⟩
      change MonoVec l.length m l at hv
      change m + l.length < N at hlt
      have hG := mkG_execSC hv
      refine ⟨mkG m l, ⟨greach_sc_iff.mpr hG, ?_⟩, ?_⟩
      · unfold Graph.size
        rw [rw_events_card hG, mkG_cnt0 hv, mkG_cnt1 hv]
        omega
      · change ((mkG m l).cnt 0, fvec (mkG m l)) = (m, l)
        rw [mkG_cnt0 hv, mkG_fvec hv]
  rw [himg, Set.ncard_coe_finset, List.toFinset_card_of_nodup (pairList_nodup N)]
  have := pairList_length N
  omega

/-- ex:rw-fix: the iterates grow strictly. -/
theorem rw_iterate_ssubset (N : ℕ) : (stepF rw SC)^[N] ∅ ⊂ (stepF rw SC)^[N + 1] ∅ := by
  have hsub : (stepF rw SC)^[N] ∅ ⊆ (stepF rw SC)^[N + 1] ∅ := by
    rw [stepF_iterate, stepF_iterate]
    rintro G ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => ?_⟩
  have := congrArg Set.ncard h
  rw [rw_iterate_ncard, rw_iterate_ncard, pow_succ] at this
  have := Nat.one_le_two_pow (n := N)
  omega

/-- ex:rw-fix: the iterates never stabilise. -/
theorem rw_not_stabilises : ¬ ∃ n, (stepF rw SC)^[n + 1] ∅ = (stepF rw SC)^[n] ∅ :=
  fun h => rw_greach_infinite ((stabilises_iff rw SC).mp h)

end RW

end Trust
