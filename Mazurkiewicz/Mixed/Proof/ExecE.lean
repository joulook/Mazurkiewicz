import Mazurkiewicz.Mixed.Proof.SuccC
import Mazurkiewicz.Mixed.Proof.ExclUnique

/-!
# Mixed with exclusive accesses: the executable explorer

The explorer of `SuccC.lean` (`succB`, `exploreX`) instantiated with the scheduler with the mate
rule and the consistency test of `scX`:

* `immCoB`, `AtomicC`, `consSCXB P`: `Graph.ImmCo`, `XProg.Atomic` with bounded quantifiers, and
  `consSCB` with the atomicity test (the executable `consSCX P`).
* `matesC`, `usableXB`, `availXC`, `nextXPC`, `nextEC`: `XProg.mates`, `ModelX.Usable`,
  `ModelX.availM`, `ModelX.nextP` and `ModelX.nextE` for `scX P`, executable.
* `tieXC T P := T.pick (consSCXB P)`: the executable tie. `tieOfX M T`: the proof-level tie of a
  selection for a `ModelX`; `tieQ9E_tieOfX`: it satisfies `TieQ9E`.
* `succEC T P := succB (consSCXB P) (tieXC T P) (nextEC P)`, `exploreEC T P fuel`.
* `immCoB_iff`, `atomicC_iff`, `consSCXB_iff`, `matesC_eq`, `usableXB_iff`, `nextEC_eq`,
  `tieXC_eq`: the executable pieces agree with the definitions (the tests and the tie on
  supported, `co`-located graphs).
* `succEC_spec` (`succB_spec_inv` for `nextE`), `searchR_E`, `reachE_finite`.
* **`exploreEC_sound`**, **`exploreEC_spec_of_not_exhausted`**, **`exploreEC_spec`**: the
  explorer visits exactly the configurations reachable by `StepE (scX P) (tieOfX (scX P) T) P`,
  each once, and reports exactly the reachable ones without next event, with pairwise distinct
  graphs, whose graphs are exactly `(scX P).SemE`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false

namespace Mixed.Pf

open Relation

variable {Q : Type} [DecidableEq Q] [Membership Val Q] [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

/-! ### Atomicity, executable -/

/-- `Graph.ImmCo` on the coherence list `l` of a location. -/
def immCoB (l : List (Ev Q)) : MSrc Q → Ev Q → Bool
  | .init, w => decide (l.head? = some w)
  | .w p, w => decide ([p, w] <:+: l)

instance (P : XProg Q) (G : Graph Q) (r w : Ev Q) : Decidable (P.RMW G r w) := by
  unfold XProg.RMW XProg.IsEx; infer_instance

instance (P : XProg Q) (G : Graph Q) (r w : Ev Q) : Decidable (P.Mate G r w) := by
  unfold XProg.Mate XProg.IsEx; infer_instance

/-- `XProg.Atomic` with bounded quantifiers. -/
def AtomicC (P : XProg Q) (G : Graph Q) : Prop :=
  ∀ r ∈ G.events, ∀ w ∈ G.events, P.RMW G r w → ∀ s ∈ (G.mrf r).toList,
    ∀ x ∈ w.lab.loc?.toList, w.IsWriteOf x → immCoB (G.co x) s w = true

instance (P : XProg Q) (G : Graph Q) : Decidable (AtomicC P G) := by
  unfold AtomicC; infer_instance

/-- The consistency test of `scX P`: `consSCB` and atomicity. -/
def consSCXB (P : XProg Q) (G : Graph Q) : Bool := G.consSCB && decide (AtomicC P G)

/-! ### The scheduler with the mate rule, executable -/

/-- `XProg.mates`, executable. -/
def matesC (P : XProg Q) (G : Graph Q) : List (Ev Q) :=
  P.threads.filterMap fun t =>
    (P.nextEv G t).filter (fun w => decide (∃ r ∈ G.events, P.Mate G r w))

/-- `ModelX.Usable` for `scX P`, executable. -/
def usableXB (P : XProg Q) (G : Graph Q) (e : Ev Q) : Bool :=
  !decide e.IsRecvB || decide (∃ s ∈ G.S, consSCXB P (G.add e (some (.snd s)) none none) = true)

/-- `ModelX.availM` for `scX P`, executable. -/
def availXC (P : XProg Q) (G : Graph Q) : List (Ev Q) :=
  P.threads.filterMap fun t => (P.nextEv G t).filter (usableXB P G)

/-- `ModelX.nextP` for `scX P`, executable. -/
def nextXPC (P : XProg Q) (G : Graph Q) : Option (Ev Q) := (availXC P G).head?

/-- `ModelX.nextE` for `scX P`, executable: the write of the first prospective pair in thread
order, if there is one; otherwise the first usable event in thread order. -/
def nextEC (P : XProg Q) (G : Graph Q) : Option (Ev Q) := (matesC P G).head?.or (nextXPC P G)

/-! ### Ties -/

/-- The executable tie of a selection for `scX P`. -/
def tieXC (T : Sel Q) (P : XProg Q) : Tie Q := T.pick (consSCXB P)

/-- The classical decision of `M.cons` for a `ModelX` (proof level). -/
noncomputable def consCX (M : ModelX Q) (H : Graph Q) : Bool :=
  @decide (M.cons H) (Classical.propDecidable _)

theorem consCX_iff (M : ModelX Q) (H : Graph Q) : consCX M H = true ↔ M.cons H := by
  unfold consCX
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- The proof-level tie of a selection for a `ModelX`. -/
noncomputable def tieOfX (M : ModelX Q) (T : Sel Q) : Tie Q := T.pick (consCX M)

/-- `tieQ9_tieOf` for `ModelX`. -/
theorem tieQ9E_tieOfX (M : ModelX Q) (T : Sel Q) : TieQ9E M (tieOfX M T) := by
  have hc : ∀ H : Graph Q, consCX M H = true ↔ M.cons H := consCX_iff M
  refine ⟨fun X e id _ h => ?_, fun X e _ ⟨s, hs, hcs⟩ => ?_⟩
  · obtain ⟨s, hs, hcs, hid⟩ := T.pick_spec (consCX M) h
    exact ⟨s, hs, (hc _).mp hcs, hid⟩
  · exact T.pick_isSome (consCX M) ⟨s, hs, (hc _).mpr hcs⟩

/-! ### The executable pieces agree with the definitions -/

theorem immCoB_iff {G : Graph Q} {x : Loc} {s : MSrc Q} {w : Ev Q} :
    immCoB (G.co x) s w = true ↔ G.ImmCo x s w := by
  cases s with
  | init => simp only [immCoB, decide_eq_true_eq, Graph.ImmCo, List.head?_eq_some_iff]
  | w p =>
    simp only [immCoB, decide_eq_true_eq, Graph.ImmCo]
    constructor
    · rintro ⟨l₁, l₂, h⟩
      exact ⟨l₁, l₂, by rw [← h]; simp⟩
    · rintro ⟨l₁, l₂, h⟩
      exact ⟨l₁, l₂, by rw [h]; simp⟩

theorem atomicC_iff (P : XProg Q) (G : Graph Q) : AtomicC P G ↔ P.Atomic G := by
  constructor
  · intro h r w hrw s hs x hx
    exact immCoB_iff.mp (h r hrw.1 w hrw.2.1 hrw s (by simp [hs]) x
      (by simp [(Ev.isWriteOf_iff.mp hx).2]) hx)
  · intro h r _ w _ hrw s hs x _ hx
    exact immCoB_iff.mpr (h r w hrw s (by simpa using hs) x hx)

/-- `consSCXB` decides the consistency of `scX P` on supported, `co`-located graphs. -/
theorem consSCXB_iff (P : XProg Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) :
    consSCXB P G = true ↔ (scX P).cons G := by
  unfold consSCXB
  rw [Bool.and_eq_true, Graph.consSCB_iff hS hC, decide_eq_true_iff, atomicC_iff]
  exact Iff.rfl

theorem matesC_eq (P : XProg Q) (G : Graph Q) : matesC P G = P.mates G := by
  unfold matesC XProg.mates
  apply List.filterMap_congr
  intro t _
  congr 1
  funext w
  rw [Bool.eq_iff_iff, decide_eq_true_iff, @decide_eq_true_iff _ (Classical.propDecidable _)]
  exact ⟨fun ⟨r, _, h⟩ => ⟨r, h⟩, fun ⟨r, h⟩ => ⟨r, h.1, h⟩⟩

theorem usableXB_iff (P : XProg Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) (e : Ev Q) :
    usableXB P G e = true ↔ (scX P).Usable G e := by
  unfold usableXB ModelX.Usable
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (consSCXB_iff P (hS.add _ _ _ _) (hC.add _ _ _ _)).mp h⟩
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (consSCXB_iff P (hS.add _ _ _ _) (hC.add _ _ _ _)).mpr h⟩

theorem availXC_eq (P : XProg Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) :
    availXC P G = (scX P).availM P.toProgram G := by
  unfold availXC ModelX.availM
  apply List.filterMap_congr
  intro t _
  congr 1
  funext e
  rw [Bool.eq_iff_iff, usableXB_iff P hS hC, @decide_eq_true_iff _ (Classical.propDecidable _)]

/-- `nextEC` is the scheduler with the mate rule of `scX P` on supported, `co`-located graphs. -/
theorem nextEC_eq (P : XProg Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) :
    nextEC P G = (scX P).nextE P G := by
  unfold nextEC nextXPC ModelX.nextE ModelX.nextP
  rw [matesC_eq, availXC_eq P hS hC]

/-- The executable tie agrees with the proof-level tie on supported, `co`-located graphs. -/
theorem tieXC_eq (T : Sel Q) (P : XProg Q) {X : Graph Q} (hS : X.Supp) (hC : X.CoLoc) (e : Ev Q) :
    tieXC T P X e = tieOfX (scX P) T X e := by
  unfold tieXC tieOfX Sel.pick Graph.cands
  congr 3
  apply Finset.filter_congr
  intro s _
  rw [consSCXB_iff P (hS.add _ _ _ _) (hC.add _ _ _ _), consCX_iff]

/-! ### The search with exclusive accesses as a search for the depth-first explorer -/

section Search

variable {M : ModelX Q} {tie : Tie Q} {P : XProg Q}

theorem reachE_iff_reachN {c : Config Q} :
    ReachE M tie P c ↔ ReflTransGen (StepN M tie (M.nextE P)) Config.init c :=
  ⟨fun h => h.lift id (fun _ _ h => stepE_iff_stepN.mp h),
    fun h => h.lift id (fun _ _ h => stepE_iff_stepN.mpr h)⟩

/-- Finitely many configurations are reachable. -/
theorem reachE_finite {k : ℕ} (hb : P.Bounded k) : {c : Config Q | ReachE M tie P c}.Finite :=
  (reachN_finite (tie := tie) schedSel_nextE hb).subset fun _ hc => reachE_iff_reachN.mp hc

/-- `SearchR` for `StepE`: terminal configurations have no step, no step leads back, and the
descendants of two different successors are disjoint (`optimalityN`). -/
theorem searchR_E (hT : TieQ9E M tie) {k : ℕ} (hb : P.Bounded k) :
    SearchR (StepE M tie P) (fun c => M.nextE P c.G = none) where
  stuck _ _ _ hn hs := by
    have h := (stepN_iff_branch.mp (stepE_iff_stepN.mp hs)).choose_spec.next
    rw [hn] at h
    cases h
  not_back _ _ hc hs hdc :=
    StepN.transGen_irrefl schedSel_nextE hT (ReachE.sound hc)
      (TransGen.head' (stepE_iff_stepN.mp hs)
        (hdc.lift id (fun _ _ h => stepE_iff_stepN.mp h)))
  disj _ _ _ _ hc h₁ h₂ hx₁ hx₂ := by
    obtain ⟨S, hS⟩ := ReachE.exists_stepSeqN hc
    obtain ⟨S₁, hS₁⟩ := StepSeqN.of_reflTransGen
      (hx₁.lift id (fun _ _ h => stepE_iff_stepN.mp h))
    obtain ⟨S₂, hS₂⟩ := StepSeqN.of_reflTransGen
      (hx₂.lift id (fun _ _ h => stepE_iff_stepN.mp h))
    have h := (optimalityN schedSel_nextE jPresE hT hb (goodE_init M tie)
      (hS.append (.cons (stepE_iff_stepN.mp h₁) hS₁))
      (hS.append (.cons (stepE_iff_stepN.mp h₂) hS₂)) rfl).1
    exact (List.cons.inj (List.append_cancel_left h)).1

end Search

/-! ### The explorer -/

/-- The executable successor function of the search with exclusive accesses under `scX P`. -/
def succEC (T : Sel Q) (P : XProg Q) (c : Config Q) : Option (List (Config Q)) :=
  succB (consSCXB P) (tieXC T P) (nextEC P) c

/-- The executable explorer of the search with exclusive accesses under `scX P`. -/
def exploreEC (T : Sel Q) (P : XProg Q) (fuel : ℕ) : ResultX Q := exploreX (succEC T P) fuel

/-- **The executable successor function is duplicate-free and is the `StepE`-successor set**, on
reachable configurations. -/
theorem succEC_spec (T : Sel Q) (P : XProg Q) :
    SuccSpecR (StepE (scX P) (tieOfX (scX P) T) P) (fun c => (scX P).nextE P c.G = none)
      (succEC T P) := by
  intro c hc
  have hI : c.InvE (scX P) P.toProgram := ReachE.sound (show ReachE _ _ _ c from hc)
  have h := succB_spec_inv (N := scX P) (tie := tieOfX (scX P) T) (P := P.toProgram)
    schedSel_nextE (fun _ hS hC => consSCXB_iff P hS hC) (fun _ hS hC e => tieXC_eq T P hS hC e)
    (fun _ hS hC => nextEC_eq P hS hC) hI
  exact ⟨h.1, fun l hl => ⟨(h.2 l hl).1, fun d => ((h.2 l hl).2 d).trans stepE_iff_stepN.symm⟩⟩

/-- Soundness of the executable explorer for every fuel. -/
theorem exploreEC_sound (T : Sel Q) {P : XProg Q} {fuel : ℕ} :
    (∀ c ∈ (exploreEC T P fuel).seen, ReachE (scX P) (tieOfX (scX P) T) P c) ∧
      ∀ c ∈ (exploreEC T P fuel).reported,
        ReachE (scX P) (tieOfX (scX P) T) P c ∧ (scX P).nextE P c.G = none :=
  exploreR_sound (succEC_spec T P)

/-- The specification of the executable explorer, for any fuel with which the run does not
report exhaustion. -/
theorem exploreEC_spec_of_not_exhausted (T : Sel Q) {P : XProg Q} {k : ℕ} (hb : P.Bounded k)
    {fuel : ℕ} (hex : (exploreEC T P fuel).exhausted = false) :
    ((exploreEC T P fuel).reported.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreEC T P fuel).reported ↔
        ReachE (scX P) (tieOfX (scX P) T) P c ∧ (scX P).nextE P c.G = none) ∧
      (∀ G, G ∈ (exploreEC T P fuel).reported.map Config.G ↔ (scX P).SemE P.toProgram G) ∧
      ((exploreEC T P fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreEC T P fuel).seen ↔ ReachE (scX P) (tieOfX (scX P) T) P c) := by
  have hT := tieQ9E_tieOfX (scX P) T
  obtain ⟨hsn, hsm, hrn, hrm⟩ :=
    exploreR_spec_of_not_exhausted (succEC_spec T P) (searchR_E hT hb) hex
  have hinj : ∀ x, ReachE (scX P) (tieOfX (scX P) T) P x →
      ∀ y, ReachE (scX P) (tieOfX (scX P) T) P y → x.G = y.G → x = y :=
    fun x hx y hy h => ReachE.eq_of_abs_eq hT hb hx hy h
  refine ⟨hrn.map_on fun x hx y hy h => hinj x ((hrm x).mp hx).1 y ((hrm y).mp hy).1 h, hrm,
    fun G => ?_, hsn.map_on fun x hx y hy h => hinj x ((hsm x).mp hx) y ((hsm y).mp hy) h, hsm⟩
  constructor
  · intro hG
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hG
    exact reported_mem_semE ((hrm c).mp hc).1 ((hrm c).mp hc).2
  · intro hG
    obtain ⟨c, hc, hcG, hn⟩ := completeE hT hb (scX_extensible P) hG
    exact List.mem_map.mpr ⟨c, (hrm c).mpr ⟨hc, hn⟩, hcG⟩

/-- **The specification of the executable explorer**: with a fuel of at least the number of
reachable configurations, the run does not report exhaustion, and the conclusions of
`exploreEC_spec_of_not_exhausted` hold. -/
theorem exploreEC_spec (T : Sel Q) {P : XProg Q} {k : ℕ} (hb : P.Bounded k) {fuel : ℕ}
    (hfuel : {c | ReachE (scX P) (tieOfX (scX P) T) P c}.ncard ≤ fuel) :
    (exploreEC T P fuel).exhausted = false ∧
      ((exploreEC T P fuel).reported.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreEC T P fuel).reported ↔
        ReachE (scX P) (tieOfX (scX P) T) P c ∧ (scX P).nextE P c.G = none) ∧
      (∀ G, G ∈ (exploreEC T P fuel).reported.map Config.G ↔ (scX P).SemE P.toProgram G) ∧
      ((exploreEC T P fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreEC T P fuel).seen ↔ ReachE (scX P) (tieOfX (scX P) T) P c) := by
  have hex : (exploreEC T P fuel).exhausted = false :=
    exploreR_not_exhausted (succEC_spec T P) (searchR_E (tieQ9E_tieOfX (scX P) T) hb)
      (reachE_finite hb) hfuel
  exact ⟨hex, exploreEC_spec_of_not_exhausted T hb hex⟩

end Mixed.Pf

#print axioms Mixed.Pf.tieQ9E_tieOfX
#print axioms Mixed.Pf.consSCXB_iff
#print axioms Mixed.Pf.nextEC_eq
#print axioms Mixed.Pf.tieXC_eq
#print axioms Mixed.Pf.succEC_spec
#print axioms Mixed.Pf.searchR_E
#print axioms Mixed.Pf.exploreEC_sound
#print axioms Mixed.Pf.exploreEC_spec_of_not_exhausted
#print axioms Mixed.Pf.exploreEC_spec
