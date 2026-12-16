import Mazurkiewicz.Mixed.Proof.ExclExit
import Mazurkiewicz.Mixed.Proof.ExclLock

/-!
# Mixed with exclusive accesses: uniqueness of runs and the lock-system corollaries

* `StepSeqE.stepSeqN`, `ReachE.exists_stepSeqN`: the exclusive search is the generic search for
  the scheduler `nextE`.
* `optimalityE_ext`, `ReachE.eq_of_abs_eq_ext` (`optimalityX`, `ReachX.eq_of_abs_eq`;
  `Condpor.Rmw.path_unique`): two runs that end in the same graph are equal, with `ExtensibleE`
  as a hypothesis. They are `optimalityN` for `nextE` and the invariant `GoodE`, with the
  deferral targets consistent by `deferConsE`.
* `lockSysX_complete`, `lockSysX_eq_of_abs_eq`, `lockSysX_blocked_of_fruitless`: the instances for
  lock programs under `scX` (`Condpor.lockSys_complete`, `lockSys_eq_of_abs_eq`,
  `lockSys_blocked_of_fruitless`); `scX` satisfies `ExtensibleE` and `ExclExtensibleE`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : ModelX Q} {P : XProg Q} {tie : Tie Q}

theorem StepSeqE.stepSeqN {c d : Config Q} {S : List (Config Q)} (h : StepSeqE M tie P c S d) :
    StepSeqN M tie (M.nextE P) c S d := by
  induction h with
  | nil c => exact .nil c
  | cons hs _ ih => exact .cons (stepE_iff_stepN.mp hs) ih

theorem ReachE.exists_stepSeqN {c : Config Q} (h : ReachE M tie P c) :
    ∃ S, StepSeqN M tie (M.nextE P) Config.init S c := by
  induction h with
  | refl => exact ⟨[], .nil _⟩
  | tail _ hs ih =>
    obtain ⟨S, hS⟩ := ih
    exact ⟨S ++ [_], hS.append (.single (stepE_iff_stepN.mp hs))⟩

theorem goodE_init (M : ModelX Q) (tie : Tie Q) : GoodE P (Config.init : Config Q) :=
  ReachE.pairOrd_pendOrd (M := M) (tie := tie) (ReflTransGen.refl)

/-- `optimalityE` with the write clauses as a hypothesis: two step sequences from the initial
configuration that end in the same graph are equal. -/
theorem optimalityE_ext (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n) (hM : ExtensibleE P M)
    {S₁ S₂ : List (Config Q)} {c₁ c₂ : Config Q}
    (h₁ : StepSeqE M tie P Config.init S₁ c₁) (h₂ : StepSeqE M tie P Config.init S₂ c₂)
    (hG : c₁.G = c₂.G) : S₁ = S₂ ∧ c₁ = c₂ :=
  optimalityN schedSel_nextE jPresE (deferConsE hT hM) hT hb (goodE_init M tie)
    h₁.stepSeqN h₂.stepSeqN hG

/-- `ReachE.eq_of_abs_eq` with the write clauses as a hypothesis: reachable configurations with
the same graph are equal. -/
theorem ReachE.eq_of_abs_eq_ext (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n)
    (hM : ExtensibleE P M) {c₁ c₂ : Config Q} (h₁ : ReachE M tie P c₁) (h₂ : ReachE M tie P c₂)
    (hG : c₁.G = c₂.G) : c₁ = c₂ := by
  obtain ⟨S₁, hS₁⟩ := h₁.exists_stepSeqN
  obtain ⟨S₂, hS₂⟩ := h₂.exists_stepSeqN
  exact (optimalityN schedSel_nextE jPresE (deferConsE hT hM) hT hb
    (goodE_init M tie) hS₁ hS₂ hG).2

/-! ### Lock programs -/

section Locks

variable (threads : List Tid) (hnd : threads.Nodup) (code : Tid → List (XOp Q))
  (init : Loc → Val) (n : ℕ)

/-- Completeness for a lock program under `scX` (`Condpor.lockSys_complete`). -/
theorem lockSysX_complete (hT : TieQ9E (scX (lockSysX threads hnd code init n)) tie)
    {G : Graph Q} (hG : (scX (lockSysX threads hnd code init n)).SemE
      (lockSysX threads hnd code init n).toProgram G) :
    ∃ c, ReachE (scX (lockSysX threads hnd code init n)) tie (lockSysX threads hnd code init n) c ∧
      c.G = G ∧
      (scX (lockSysX threads hnd code init n)).nextE (lockSysX threads hnd code init n) c.G = none :=
  completeE hT (lockSysX_bounded threads hnd code init n) (scX_extensible _) hG

/-- No graph of a lock program is reached twice (`Condpor.lockSys_eq_of_abs_eq`). -/
theorem lockSysX_eq_of_abs_eq (hT : TieQ9E (scX (lockSysX threads hnd code init n)) tie)
    {c₁ c₂ : Config Q}
    (h₁ : ReachE (scX (lockSysX threads hnd code init n)) tie (lockSysX threads hnd code init n) c₁)
    (h₂ : ReachE (scX (lockSysX threads hnd code init n)) tie (lockSysX threads hnd code init n) c₂)
    (hG : c₁.G = c₂.G) : c₁ = c₂ :=
  ReachE.eq_of_abs_eq_ext hT (lockSysX_bounded threads hnd code init n) (scX_extensible _) h₁ h₂ hG

/-- A fruitless reached configuration of a lock program is blocked
(`Condpor.lockSys_blocked_of_fruitless`). -/
theorem lockSysX_blocked_of_fruitless {c : Config Q}
    (hc : ReachE (scX (lockSysX threads hnd code init n)) tie (lockSysX threads hnd code init n) c)
    (hfr : ¬ ∃ c', ReflTransGen (StepE (scX (lockSysX threads hnd code init n)) tie
      (lockSysX threads hnd code init n)) c c' ∧
      (scX (lockSysX threads hnd code init n)).FullM (lockSysX threads hnd code init n).toProgram c'.G) :
    ¬ ∃ c₁, StepE (scX (lockSysX threads hnd code init n)) tie (lockSysX threads hnd code init n) c c₁ :=
  blocked_of_fruitlessE (lockSysX_bounded threads hnd code init n) (scX_extensible _)
    (scX_exclExtensible _) hc hfr

end Locks

end Mixed.Pf

#print axioms Mixed.Pf.optimalityE_ext
#print axioms Mixed.Pf.ReachE.eq_of_abs_eq_ext
#print axioms Mixed.Pf.lockSysX_complete
#print axioms Mixed.Pf.lockSysX_eq_of_abs_eq
#print axioms Mixed.Pf.lockSysX_blocked_of_fruitless
