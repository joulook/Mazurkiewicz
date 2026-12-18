import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Mutual exclusion on one monitor

The events on one monitor are lock and unlock events of threads. A thread
may lock a monitor it holds (a reentrant block); such a block gives a lock
and an unlock event like every other block. The events of one thread are
grouped into *blocks*: an outermost lock event, its unlock event, and the
events of the reentrant blocks in between.

The condition of the synchronization order for monitors, (so-3), says: at
every lock event `l`, every other thread has as many lock as unlock events
before `l`. This file proves that (so-3) holds iff the blocks are intervals
of the synchronization order (`Jmt.Monitor.so3_iff_intervals`), that it is
enough to require (so-3) at the outermost lock events
(`Jmt.Monitor.so3_of_so3o`), and that two events of different threads are
ordered like the outermost lock events of their blocks
(`Jmt.Monitor.so_iff_so_o`).

The program order is not part of the structure. What the proofs need from
it is stated in `Jmt.Monitor.Blocks`: the outermost lock event is the first
and its unlock event the last event of a block, a block is balanced, a
proper nonempty prefix of a block has more lock than unlock events, and the
blocks of one thread do not overlap.
-/

noncomputable section

namespace Jmt

/-- The events on one monitor. -/
structure Monitor (Ev Tid : Type*) where
  /-- the events -/
  S : Finset Ev
  /-- the thread of an event -/
  tid : Ev → Tid
  /-- lock events; the other events are unlock events -/
  lock : Ev → Prop
  /-- the outermost lock event of the block of an event -/
  o : Ev → Ev
  /-- the unlock event of an outermost lock event -/
  u : Ev → Ev
  /-- the synchronization order -/
  so : Ev → Ev → Prop

namespace Monitor

variable {Ev Tid : Type*} (M : Monitor Ev Tid)

open Classical in
/-- `1` for a lock event, `-1` for an unlock event. -/
def sgn (e : Ev) : ℤ := if M.lock e then 1 else -1

open Classical in
/-- Lock events minus unlock events of the block of `l` before `x`. -/
def blockExc (l x : Ev) : ℤ :=
  ∑ e ∈ M.S.filter (fun e => M.o e = l ∧ M.so e x), M.sgn e

open Classical in
/-- Lock events minus unlock events of thread `t` before `x`. -/
def threadExc (t : Tid) (x : Ev) : ℤ :=
  ∑ e ∈ M.S.filter (fun e => M.tid e = t ∧ M.so e x), M.sgn e

/-- The synchronization order is a strict total order on the events, and the
blocks have the properties that follow from the program order. An event `l`
with `M.o l = l` is an outermost lock event. -/
structure Blocks : Prop where
  so_irrefl : ∀ a, ¬ M.so a a
  so_trans : ∀ a b c, M.so a b → M.so b c → M.so a c
  so_total : ∀ a ∈ M.S, ∀ b ∈ M.S, a ≠ b → M.so a b ∨ M.so b a
  o_mem : ∀ e ∈ M.S, M.o e ∈ M.S
  o_o : ∀ e ∈ M.S, M.o (M.o e) = M.o e
  o_lock : ∀ e ∈ M.S, M.lock (M.o e)
  o_tid : ∀ e ∈ M.S, M.tid (M.o e) = M.tid e
  /-- the outermost lock event is the first event of its block -/
  first : ∀ e ∈ M.S, M.o e = e ∨ M.so (M.o e) e
  /-- its unlock event is the last event of the block -/
  last : ∀ e ∈ M.S, e = M.u (M.o e) ∨ M.so e (M.u (M.o e))
  /-- a block has as many lock as unlock events -/
  bal_full : ∀ l ∈ M.S, M.o l = l → ∀ x, M.so (M.u l) x → M.blockExc l x = 0
  /-- a proper nonempty prefix of a block has more lock than unlock events -/
  bal_pos : ∀ l ∈ M.S, M.o l = l → ∀ x, M.so l x → ¬ M.so (M.u l) x → 0 < M.blockExc l x
  /-- the blocks of one thread do not overlap -/
  same : ∀ l ∈ M.S, ∀ l' ∈ M.S, M.o l = l → M.o l' = l' → M.tid l = M.tid l' →
    M.so l l' → M.so (M.u l) l'

/-- (so-3): at a lock event, every other thread has as many lock as unlock
events before it. -/
def So3 : Prop :=
  ∀ l ∈ M.S, M.lock l → ∀ t, t ≠ M.tid l → M.threadExc t l = 0

/-- (so-3) at the outermost lock events. -/
def So3o : Prop :=
  ∀ l ∈ M.S, M.o l = l → ∀ t, t ≠ M.tid l → M.threadExc t l = 0

/-- The blocks are intervals: an outermost lock event after another one is
after the unlock event of that one. -/
def Intervals : Prop :=
  ∀ l ∈ M.S, ∀ l' ∈ M.S, M.o l = l → M.o l' = l' → M.so l l' → M.so (M.u l) l'

variable {M}

open Classical in
theorem blockExc_of_not_so (h : M.Blocks) {l x : Ev}
    (hso : ¬ M.so l x) : M.blockExc l x = 0 := by
  unfold blockExc
  refine Finset.sum_eq_zero fun e he => ?_
  rw [Finset.mem_filter] at he
  obtain ⟨heS, heo, hex⟩ := he
  exfalso
  apply hso
  rcases h.first e heS with h1 | h1
  · rw [← heo, h1]
    exact hex
  · rw [heo] at h1
    exact h.so_trans _ _ _ h1 hex

theorem blockExc_nonneg (h : M.Blocks) {l : Ev} (hl : l ∈ M.S) (hol : M.o l = l) (x : Ev) :
    0 ≤ M.blockExc l x := by
  by_cases h1 : M.so l x
  · by_cases h2 : M.so (M.u l) x
    · exact (h.bal_full l hl hol x h2).ge
    · exact (h.bal_pos l hl hol x h1 h2).le
  · exact (blockExc_of_not_so h h1).ge

open Classical in
/-- The excess of a thread is the sum of the excesses of its blocks. -/
theorem threadExc_eq (h : M.Blocks) (t : Tid) (x : Ev) :
    M.threadExc t x =
      ∑ l ∈ M.S.filter (fun l => M.o l = l ∧ M.tid l = t), M.blockExc l x := by
  have hmaps : ∀ e ∈ M.S.filter (fun e => M.tid e = t ∧ M.so e x),
      M.o e ∈ M.S.filter (fun l => M.o l = l ∧ M.tid l = t) := by
    intro e he
    rw [Finset.mem_filter] at he ⊢
    exact ⟨h.o_mem e he.1, h.o_o e he.1, (h.o_tid e he.1).trans he.2.1⟩
  unfold threadExc
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Finset.mem_filter] at hl
  unfold blockExc
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨he, -, hso⟩, hol⟩
    exact ⟨he, hol, hso⟩
  · rintro ⟨he, hol, hso⟩
    refine ⟨⟨he, ?_, hso⟩, hol⟩
    rw [← h.o_tid e he, hol]
    exact hl.2.2

open Classical in
/-- If the blocks are intervals, (so-3) holds. -/
theorem so3_of_intervals (h : M.Blocks) (hI : M.Intervals) : M.So3 := by
  intro l0 hl0 _ t ht
  rw [threadExc_eq h]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [Finset.mem_filter] at hl
  obtain ⟨hlS, hol, htl⟩ := hl
  have hL := h.o_mem l0 hl0
  have hoL := h.o_o l0 hl0
  by_cases hso : M.so l l0
  · apply h.bal_full l hlS hol
    have hne : l ≠ M.o l0 := fun heq =>
      ht (htl.symm.trans ((congrArg M.tid heq).trans (h.o_tid l0 hl0)))
    rcases h.so_total l hlS _ hL hne with h1 | h1
    · have h2 := hI l hlS _ hL hol hoL h1
      rcases h.first l0 hl0 with h3 | h3
      · rw [h3] at h2
        exact h2
      · exact h.so_trans _ _ _ h2 h3
    · exfalso
      have h2 := hI _ hL l hlS hoL hol h1
      have h4 : M.so (M.u (M.o l0)) l0 := h.so_trans _ _ _ h2 hso
      rcases h.last l0 hl0 with h3 | h3
      · rw [← h3] at h4
        exact h.so_irrefl _ h4
      · exact h.so_irrefl _ (h.so_trans _ _ _ h3 h4)
  · exact blockExc_of_not_so h hso

open Classical in
/-- (so-3) at the outermost lock events makes the blocks intervals. -/
theorem intervals_of_so3o (h : M.Blocks) (h3 : M.So3o) : M.Intervals := by
  intro l hl l' hl' hol hol' hso
  by_cases ht : M.tid l = M.tid l'
  · exact h.same l hl l' hl' hol hol' ht hso
  · by_contra hn
    have hz := h3 l' hl' hol' (M.tid l) ht
    rw [threadExc_eq h] at hz
    have hpos := h.bal_pos l hl hol l' hso hn
    have hmem : l ∈ M.S.filter (fun l0 => M.o l0 = l0 ∧ M.tid l0 = M.tid l) := by
      rw [Finset.mem_filter]
      exact ⟨hl, hol, rfl⟩
    have hle : M.blockExc l l' ≤
        ∑ l0 ∈ M.S.filter (fun l0 => M.o l0 = l0 ∧ M.tid l0 = M.tid l), M.blockExc l0 l' :=
      Finset.single_le_sum (f := fun l0 => M.blockExc l0 l')
        (fun l0 hl0 => by
          rw [Finset.mem_filter] at hl0
          exact blockExc_nonneg h hl0.1 hl0.2.1 l') hmem
    linarith

theorem so3o_of_so3 (h : M.Blocks) (h3 : M.So3) : M.So3o := by
  intro l hl hol t ht
  have hlock : M.lock l := by
    have := h.o_lock l hl
    rwa [hol] at this
  exact h3 l hl hlock t ht

/-- **Mutual exclusion.** (so-3) holds iff the blocks are intervals of the
synchronization order. -/
theorem so3_iff_intervals (h : M.Blocks) : M.So3 ↔ M.Intervals :=
  ⟨fun h3 => intervals_of_so3o h (so3o_of_so3 h h3), so3_of_intervals h⟩

/-- (so-3) at the lock events of reentrant blocks follows from (so-3) at the
outermost lock events. -/
theorem so3_of_so3o (h : M.Blocks) (h3 : M.So3o) : M.So3 :=
  so3_of_intervals h (intervals_of_so3o h h3)

theorem so_of_so_o (h : M.Blocks) (hI : M.Intervals) {e e' : Ev} (he : e ∈ M.S)
    (he' : e' ∈ M.S) (hso : M.so (M.o e) (M.o e')) : M.so e e' := by
  have h1 := hI _ (h.o_mem e he) _ (h.o_mem e' he') (h.o_o e he) (h.o_o e' he') hso
  have h2 : M.so e (M.o e') := by
    rcases h.last e he with h3 | h3
    · exact h3 ▸ h1
    · exact h.so_trans _ _ _ h3 h1
  rcases h.first e' he' with h3 | h3
  · rw [h3] at h2
    exact h2
  · exact h.so_trans _ _ _ h2 h3

/-- If the blocks are intervals, two events of different threads are ordered
like the outermost lock events of their blocks. In particular an unlock event
is before a lock event of another thread iff its block is before the block of
the lock event. -/
theorem so_iff_so_o (h : M.Blocks) (hI : M.Intervals) {e e' : Ev} (he : e ∈ M.S)
    (he' : e' ∈ M.S) (ht : M.tid e ≠ M.tid e') : M.so e e' ↔ M.so (M.o e) (M.o e') := by
  constructor
  · intro hso
    by_contra hn
    have hne : M.o e' ≠ M.o e := fun heq =>
      ht (((h.o_tid e he).symm.trans (congrArg M.tid heq.symm)).trans (h.o_tid e' he'))
    rcases h.so_total _ (h.o_mem e' he') _ (h.o_mem e he) hne with h1 | h1
    · exact h.so_irrefl _ (h.so_trans _ _ _ hso (so_of_so_o h hI he' he h1))
    · exact hn h1
  · exact so_of_so_o h hI he he'

end Monitor

end Jmt
