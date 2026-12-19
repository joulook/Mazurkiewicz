import Mazurkiewicz.Mixed.Proof.ExclBasic

/-!
# Mixed: schedulers

The search `StepN M tie next` is parametric in the scheduler `next : Graph Q → Option (Ev Q)`.
A scheduler belongs to the class `Sched M P` when it picks an available event (an event of
`M.availM P G`: the next event of some thread of `P`, usable in `G`) and picks none exactly
when the graph is full. No order among the threads is assumed.

* `Sched`, `Sched.schedSel`, `Sched.of_schedSel`: the class and the selection contract
  `SchedSel` with no pending writes are the same thing.
* `SchedE`: a scheduler with the mate rule: if some exclusive read has a prospective write,
  such a write is chosen.
* `ModelX.nextBy M P σ`: the first available event in a thread order `σ G` that may depend on
  the graph; `sched_nextBy` (any permutation of the threads), `sched_nextP` (the threads in
  program order). `ModelX.withMates`: the mate rule added to a scheduler, `schedE_withMates`;
  `schedE_nextE`, `schedE_nextByE`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-! ### The class -/

/-- A scheduler picks an available event, and none exactly when the graph is full. -/
structure Sched (M : ModelX Q) (P : Program Q) (next : Graph Q → Option (Ev Q)) : Prop where
  /-- the chosen event is available -/
  avail : ∀ G e, next G = some e → e ∈ M.availM P G
  /-- no event is chosen iff the graph is full -/
  none_iff : ∀ G, next G = none ↔ M.FullM P G

/-- A scheduler with the mate rule: the write of a prospective pair goes first. -/
structure SchedE (M : ModelX Q) (P : XProg Q) (next : Graph Q → Option (Ev Q)) : Prop
    extends Sched M P.toProgram next where
  /-- if some pair is prospective, the write of such a pair is chosen -/
  mate_first : ∀ G, (∃ r w, P.Mate G r w) → ∃ r w, P.Mate G r w ∧ next G = some w

variable {M : ModelX Q} {P : Program Q} {next : Graph Q → Option (Ev Q)}

/-- A scheduler satisfies the selection contract with no write that must go first. -/
theorem Sched.schedSel (h : Sched M P next) : SchedSel M P (fun _ _ => False) next where
  avail := h.avail
  none_iff := h.none_iff
  pend_write _ _ h := h.elim
  pend_avail _ _ h := h.elim
  pend_first _ h := by obtain ⟨_, h⟩ := h; exact h.elim

/-- The selection contract makes a scheduler. -/
theorem Sched.of_schedSel {pend : Graph Q → Ev Q → Prop} (h : SchedSel M P pend next) :
    Sched M P next :=
  ⟨h.avail, h.none_iff⟩

/-! ### Schedulers by thread orders -/

/-- The first available event in the thread order `σ G`. -/
noncomputable def ModelX.nextBy (M : ModelX Q) (P : Program Q) (σ : Graph Q → List Tid)
    (G : Graph Q) : Option (Ev Q) :=
  ((σ G).filterMap fun t =>
    (P.nextEv G t).filter (fun e => @decide (M.Usable G e) (Classical.propDecidable _))).head?

/-- The first available event in any permutation of the threads is a scheduler. -/
theorem sched_nextBy {σ : Graph Q → List Tid} (hσ : ∀ G, (σ G).Perm P.threads) :
    Sched M P (M.nextBy P σ) where
  avail G e h := by
    have hp := (hσ G).filterMap fun t =>
      (P.nextEv G t).filter (fun e => @decide (M.Usable G e) (Classical.propDecidable _))
    exact hp.subset (List.mem_of_mem_head? h)
  none_iff G := by
    have hp := (hσ G).filterMap fun t =>
      (P.nextEv G t).filter (fun e => @decide (M.Usable G e) (Classical.propDecidable _))
    unfold ModelX.nextBy ModelX.FullM ModelX.availM
    rw [List.head?_eq_none_iff, ← List.length_eq_zero_iff, hp.length_eq, List.length_eq_zero_iff]

/-- The first available event in the order of the threads is a scheduler. -/
theorem sched_nextP (M : ModelX Q) (P : Program Q) : Sched M P (M.nextP P) :=
  Sched.of_schedSel (schedSel_nextP M P)

/-! ### The mate rule -/

/-- The mate rule added to a scheduler: the write of the first prospective pair in thread
order, if there is one, else the choice of `next`. -/
noncomputable def ModelX.withMates (P : XProg Q) (next : Graph Q → Option (Ev Q))
    (G : Graph Q) : Option (Ev Q) :=
  (P.mates G).head?.or (next G)

theorem schedE_withMates {P : XProg Q} (h : Sched M P.toProgram next) :
    SchedE M P (ModelX.withMates P next) where
  avail G e he := by
    unfold ModelX.withMates at he
    cases hm : P.mates G with
    | nil =>
      rw [hm] at he
      exact h.avail G e he
    | cons w l =>
      rw [hm] at he
      simp only [List.head?_cons, Option.some_or, Option.some.injEq] at he
      subst he
      obtain ⟨r, hr⟩ := mem_mates.mp (hm ▸ List.mem_cons_self : w ∈ P.mates G)
      exact mem_availM_of_mate hr
  none_iff G := by
    rw [← h.none_iff]
    unfold ModelX.withMates
    cases hm : P.mates G with
    | nil => rfl
    | cons w l =>
      obtain ⟨r, hr⟩ := mem_mates.mp (hm ▸ List.mem_cons_self : w ∈ P.mates G)
      have hav := mem_availM_of_mate (M := M) hr
      simp only [List.head?_cons, Option.some_or, reduceCtorEq, false_iff]
      intro hn
      have hf := (h.none_iff G).mp hn
      unfold ModelX.FullM at hf
      rw [hf] at hav
      exact List.not_mem_nil hav
  mate_first G hex := by
    obtain ⟨r, w, hw⟩ := hex
    cases hm : P.mates G with
    | nil => exact absurd (hm ▸ mem_mates.mpr ⟨r, hw⟩) List.not_mem_nil
    | cons w₀ l =>
      obtain ⟨r₀, hr₀⟩ := mem_mates.mp (hm ▸ List.mem_cons_self : w₀ ∈ P.mates G)
      refine ⟨r₀, w₀, hr₀, ?_⟩
      unfold ModelX.withMates
      rw [hm]
      rfl

/-- The scheduler with the mate rule of the search with exclusive accesses. -/
theorem schedE_nextE (M : ModelX Q) (P : XProg Q) : SchedE M P (M.nextE P) :=
  schedE_withMates (sched_nextP M P.toProgram)

/-- The mate rule on top of any permutation of the threads. -/
noncomputable def ModelX.nextByE (M : ModelX Q) (P : XProg Q) (σ : Graph Q → List Tid) :
    Graph Q → Option (Ev Q) :=
  ModelX.withMates P (M.nextBy P.toProgram σ)

theorem schedE_nextByE {P : XProg Q} {σ : Graph Q → List Tid}
    (hσ : ∀ G, (σ G).Perm P.threads) : SchedE M P (M.nextByE P σ) :=
  schedE_withMates (sched_nextBy hσ)

end Mixed.Pf
