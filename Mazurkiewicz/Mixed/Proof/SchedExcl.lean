import Mazurkiewicz.Mixed.Proof.SchedExec
import Mazurkiewicz.Mixed.Proof.ExecE

/-!
# Mixed with exclusive accesses: the executable explorer for every scheduler with the mate rule

* `exploreSchedE_spec_of_not_exhausted`, `exploreSchedE_spec`: for a model with the write
  clauses and a scheduler with the mate rule (`SchedE`), the executable explorer run with an
  executable scheduler that agrees with it reports pairwise distinct graphs, exactly the
  semantics, and visits every reached configuration once.
* `withMatesC`, `withMatesC_eq`: the mate rule added to an executable scheduler agrees with
  `ModelX.withMates`; so every executable scheduler of the class `Sched` with the mate rule
  added is covered.
* The instances for `scX` and `mixX`; `lockSysX_completeN`: completeness of the lock programs
  for every scheduler with the mate rule.
* `ModelX.nextRot`, `sched_nextRot`, `nextRotC`, `nextRotC_eq`: a scheduler of the class that
  depends on the size of the graph (the `|G|`-th available event, cyclically), and its
  executable form.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-! ### A scheduler that depends on the graph -/

/-- The available event at position `|G| mod n` of the `n` available events. -/
noncomputable def ModelX.nextRot (M : ModelX Q) (P : Program Q) (G : Graph Q) : Option (Ev Q) :=
  (M.availM P G)[G.events.card % (M.availM P G).length]?

theorem sched_nextRot {M : ModelX Q} {P : Program Q} : Sched M P (M.nextRot P) where
  avail _ _ h := List.mem_of_getElem? h
  none_iff G := by
    unfold ModelX.nextRot ModelX.FullM
    constructor
    · intro h
      by_contra hne
      have hpos : 0 < (M.availM P G).length := List.length_pos_iff.mpr hne
      rw [List.getElem?_eq_getElem (Nat.mod_lt _ hpos)] at h
      cases h
    · intro h
      rw [h]
      rfl

section Exec

variable [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

/-- `ModelX.nextRot` for `scX P`, executable. -/
def nextRotC (P : XProg Q) (G : Graph Q) : Option (Ev Q) :=
  (availXC P G)[G.events.card % (availXC P G).length]?

theorem nextRotC_eq (P : XProg Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) :
    nextRotC P G = (scX P).nextRot P.toProgram G := by
  unfold nextRotC ModelX.nextRot
  rw [availXC_eq P hS hC]

/-- The mate rule added to an executable scheduler. -/
def withMatesC (P : XProg Q) (nextB : Graph Q → Option (Ev Q)) (G : Graph Q) : Option (Ev Q) :=
  (matesC P G).head?.or (nextB G)

set_option linter.unusedDecidableInType false in
theorem withMatesC_eq (P : XProg Q) {nextB next : Graph Q → Option (Ev Q)}
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) {G : Graph Q} (hS : G.Supp)
    (hC : G.CoLoc) : withMatesC P nextB G = ModelX.withMates P next G := by
  unfold withMatesC ModelX.withMates
  rw [matesC_eq, hnext G hS hC]

/-! ### Every `ModelX` with the write clauses -/

section AnyModel

variable {M : ModelX Q} {P : XProg Q} {tie : Tie Q} {next nextB : Graph Q → Option (Ev Q)}
  {consB : Graph Q → Bool} {tieB : Tie Q}

/-- **The explorer with exclusive accesses for every scheduler with the mate rule**,
conditional on a completed run. -/
theorem exploreSchedE_spec_of_not_exhausted (hσ : SchedE M P next) (hT : TieQ9E M tie) {k : ℕ}
    (hb : P.Bounded k) (hM : ExtensibleE P M)
    (hcons : ∀ G : Graph Q, G.Supp → G.CoLoc → (consB G = true ↔ M.cons G))
    (htie : ∀ X : Graph Q, X.Supp → X.CoLoc → ∀ e, tieB X e = tie X e)
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) {fuel : ℕ}
    (hex : (exploreX (succB consB tieB nextB) fuel).exhausted = false) :
    ((exploreX (succB consB tieB nextB) fuel).reported.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreX (succB consB tieB nextB) fuel).reported ↔
        ReachN M tie next c ∧ next c.G = none) ∧
      (∀ G, G ∈ (exploreX (succB consB tieB nextB) fuel).reported.map Config.G ↔
        M.SemE P.toProgram G) ∧
      ((exploreX (succB consB tieB nextB) fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreX (succB consB tieB nextB) fuel).seen ↔ ReachN M tie next c) := by
  obtain ⟨hrn, hrm, hsn, hsm⟩ :=
    exploreSched_search_of_not_exhausted hσ.toSched hT hb hcons htie hnext hex
  refine ⟨hrn, hrm, fun G => ?_, hsn, hsm⟩
  constructor
  · intro hG
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hG
    exact hσ.reported_mem_semE ((hrm c).mp hc).1 ((hrm c).mp hc).2
  · intro hG
    obtain ⟨c, hc, hcG, hn⟩ := hσ.complete hT hb hM hG
    exact List.mem_map.mpr ⟨c, (hrm c).mpr ⟨hc, hn⟩, hcG⟩

/-- With a fuel of at least the number of reached configurations the run completes, and the
conclusions of `exploreSchedE_spec_of_not_exhausted` hold. -/
theorem exploreSchedE_spec (hσ : SchedE M P next) (hT : TieQ9E M tie) {k : ℕ}
    (hb : P.Bounded k) (hM : ExtensibleE P M)
    (hcons : ∀ G : Graph Q, G.Supp → G.CoLoc → (consB G = true ↔ M.cons G))
    (htie : ∀ X : Graph Q, X.Supp → X.CoLoc → ∀ e, tieB X e = tie X e)
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) {fuel : ℕ}
    (hfuel : {c | ReachN M tie next c}.ncard ≤ fuel) :
    (exploreX (succB consB tieB nextB) fuel).exhausted = false ∧
      ((exploreX (succB consB tieB nextB) fuel).reported.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreX (succB consB tieB nextB) fuel).reported ↔
        ReachN M tie next c ∧ next c.G = none) ∧
      (∀ G, G ∈ (exploreX (succB consB tieB nextB) fuel).reported.map Config.G ↔
        M.SemE P.toProgram G) ∧
      ((exploreX (succB consB tieB nextB) fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreX (succB consB tieB nextB) fuel).seen ↔ ReachN M tie next c) := by
  have hex := exploreSched_not_exhausted hσ.toSched hT hb hcons htie hnext hfuel
  exact ⟨hex, exploreSchedE_spec_of_not_exhausted hσ hT hb hM hcons htie hnext hex⟩

end AnyModel

/-! ### The instances -/

section Inst

variable {P : XProg Q} {next nextB : Graph Q → Option (Ev Q)}

/-- The explorer under `scX` for every scheduler with the mate rule. -/
theorem exploreSchedSCX_spec_of_not_exhausted (T : Sel Q) (hσ : SchedE (scX P) P next)
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) {k : ℕ} (hb : P.Bounded k)
    {fuel : ℕ}
    (hex : (exploreX (succB (consSCXB P) (tieXC T P) nextB) fuel).exhausted = false) :
    let R := exploreX (succB (consSCXB P) (tieXC T P) nextB) fuel
    (R.reported.map Config.G).Nodup ∧
      (∀ c, c ∈ R.reported ↔ ReachN (scX P) (tieOfX (scX P) T) next c ∧ next c.G = none) ∧
      (∀ G, G ∈ R.reported.map Config.G ↔ (scX P).SemE P.toProgram G) ∧
      (R.seen.map Config.G).Nodup ∧
      (∀ c, c ∈ R.seen ↔ ReachN (scX P) (tieOfX (scX P) T) next c) :=
  exploreSchedE_spec_of_not_exhausted hσ (tieQ9E_tieOfX (scX P) T) hb (scX_extensible P)
    (fun _ hS hC => consSCXB_iff P hS hC) (fun _ hS hC e => tieXC_eq T P hS hC e) hnext hex

/-- The explorer under `mixX` for every scheduler with the mate rule. -/
theorem exploreSchedMixX_spec_of_not_exhausted (T : Sel Q) (hσ : SchedE (mixX P) P next)
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) {k : ℕ} (hb : P.Bounded k)
    {fuel : ℕ}
    (hex : (exploreX (succB (consMixXB P) (tieMixXC T P) nextB) fuel).exhausted = false) :
    let R := exploreX (succB (consMixXB P) (tieMixXC T P) nextB) fuel
    (R.reported.map Config.G).Nodup ∧
      (∀ c, c ∈ R.reported ↔ ReachN (mixX P) (tieOfX (mixX P) T) next c ∧ next c.G = none) ∧
      (∀ G, G ∈ R.reported.map Config.G ↔ (mixX P).SemE P.toProgram G) ∧
      (R.seen.map Config.G).Nodup ∧
      (∀ c, c ∈ R.seen ↔ ReachN (mixX P) (tieOfX (mixX P) T) next c) :=
  exploreSchedE_spec_of_not_exhausted hσ (tieQ9E_tieOfX (mixX P) T) hb (mixX_extensible P)
    (fun _ hS hC => consMixXB_iff P hS hC) (fun _ hS hC e => tieMixXC_eq T P hS hC e) hnext hex

end Inst

end Exec

/-! ### Lock programs -/

/-- **Completeness of the lock programs** under `scX` for every scheduler with the mate rule. -/
theorem lockSysX_completeN {threads : List Tid} {hnd : threads.Nodup}
    {code : Tid → List (XOp Q)} {init : Loc → Val} {n : ℕ} {tie : Tie Q}
    {next : Graph Q → Option (Ev Q)}
    (hσ : SchedE (scX (lockSysX threads hnd code init n)) (lockSysX threads hnd code init n) next)
    (hT : TieQ9E (scX (lockSysX threads hnd code init n)) tie) {G : Graph Q}
    (hG : (scX (lockSysX threads hnd code init n)).SemE
      (lockSysX threads hnd code init n).toProgram G) :
    ∃ c, ReachN (scX (lockSysX threads hnd code init n)) tie next c ∧ c.G = G ∧
      next c.G = none :=
  hσ.complete hT (lockSysX_bounded threads hnd code init n) (scX_extensible _) hG

end Mixed.Pf
