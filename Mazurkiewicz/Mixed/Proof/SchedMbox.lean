import Mazurkiewicz.Mixed.Proof.SchedExcl
import Mazurkiewicz.Mixed.Proof.MboxExec

/-!
# Mixed with mailbox messages: every scheduler

* `exploreSchedAll_spec_of_not_exhausted`: the executable explorer of `Model.all` with any
  executable scheduler that agrees with a scheduler of the class `Sched` reports pairwise
  distinct graphs, exactly the semantics.
* `exploreSchedAllX_spec_of_not_exhausted`: the same for `allX` (mailbox messages and exclusive
  accesses) and every scheduler with the mate rule.
* `reachN_all_iff_mix`: for a program without mailbox sends, `Model.all` and `Model.mix` have
  the same search, for two schedulers of the two classes that agree on the graphs without
  mailbox sends.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

variable {Q : Type} [DecidableEq Q] [Membership Val Q] [∀ (v : Val) (q : Q), Decidable (v ∈ q)]
  {P : Program Q} {next nextB : Graph Q → Option (Ev Q)}

/-- The explorer with mailbox messages for every scheduler. -/
theorem exploreSchedAll_spec_of_not_exhausted (T : Sel Q)
    (hS : Sched (Model.all : Model Q).toModelX P next)
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) {k : ℕ} (hb : P.Bounded k)
    {fuel : ℕ}
    (hex : (exploreX (succB (fun G => G.consAllB) (tieAllC T) nextB) fuel).exhausted = false) :
    let R := exploreX (succB (fun G => G.consAllB) (tieAllC T) nextB) fuel
    (R.reported.map Config.G).Nodup ∧
      (∀ c, c ∈ R.reported ↔ ReachN Model.all.toModelX (tieOf Model.all T) next c ∧ next c.G = none) ∧
      (∀ G, G ∈ R.reported.map Config.G ↔ Model.all.Sem P G) ∧
      (R.seen.map Config.G).Nodup ∧
      (∀ c, c ∈ R.seen ↔ ReachN Model.all.toModelX (tieOf Model.all T) next c) :=
  exploreSched_spec_of_not_exhausted hS (tieQ9_tieOf (Model.all : Model Q) T) hb
    (fun _ hS hC => Graph.consAllB_iff hS hC) (fun _ hS hC e => tieAllC_eq T hS hC e) hnext hex

/-- The explorer with mailbox messages and exclusive accesses for every scheduler with the mate
rule. -/
theorem exploreSchedAllX_spec_of_not_exhausted (T : Sel Q) {X : XProg Q}
    (hσ : SchedE (allX X) X next)
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) {k : ℕ} (hb : X.Bounded k)
    {fuel : ℕ}
    (hex : (exploreX (succB (consAllXB X) (tieAllXC T X) nextB) fuel).exhausted = false) :
    let R := exploreX (succB (consAllXB X) (tieAllXC T X) nextB) fuel
    (R.reported.map Config.G).Nodup ∧
      (∀ c, c ∈ R.reported ↔ ReachN (allX X) (tieOfX (allX X) T) next c ∧ next c.G = none) ∧
      (∀ G, G ∈ R.reported.map Config.G ↔ (allX X).SemE X.toProgram G) ∧
      (R.seen.map Config.G).Nodup ∧
      (∀ c, c ∈ R.seen ↔ ReachN (allX X) (tieOfX (allX X) T) next c) :=
  exploreSchedE_spec_of_not_exhausted hσ (tieQ9E_tieOfX (allX X) T) hb (allX_extensible X)
    (fun _ hS hC => consAllXB_iff X hS hC) (fun _ hS hC e => tieAllXC_eq T X hS hC e) hnext hex

omit [∀ (v : Val) (q : Q), Decidable (v ∈ q)] in
/-- Without mailbox sends, `Model.all` and `Model.mix` have the same search, for two schedulers
of the two classes that agree on the graphs without mailbox sends. -/
theorem reachN_all_iff_mix {next₁ next₂ : Graph Q → Option (Ev Q)} (T : Sel Q)
    (hm : P.NoSendOf .mbox) (hS₁ : Sched Model.all.toModelX P next₁)
    (hS₂ : Sched Model.mix.toModelX P next₂)
    (hagree : ∀ G : Graph Q, (∀ a ∈ G.events, ¬ a.SendOf .mbox) → next₁ G = next₂ G)
    {c : Config Q} :
    ReachN Model.all.toModelX (tieOf Model.all T) next₁ c ↔
      ReachN Model.mix.toModelX (tieOf Model.mix T) next₂ c :=
  reachN_congr (fun a => ¬ a.SendOf .mbox) T (fun _ hH => consAll_iff_mix hH)
    (fun _ _ _ h => hm.not_nextEv h) (fun _ hE => hm.not_exec hE) hS₁ hS₂ hagree

end Mixed.Pf
