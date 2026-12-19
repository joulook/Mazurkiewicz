import Mazurkiewicz.Mixed.Proof.SchedSearch
import Mazurkiewicz.Mixed.Proof.MixExec

/-!
# Mixed: the executable explorer for every scheduler

The executable successor function `succB consB tieB nextB` takes the scheduler as an argument.
For an executable scheduler `nextB` that agrees with a scheduler `next` of the class `Sched` on
supported, `co`-located graphs (and a test and a tie that agree with the model and the
proof-level tie there):

* `succB_specR`: on reached configurations, `succB` lists the successors of `StepN` without
  duplicates, for every `ModelX`.
* `exploreSched_sound` (every fuel), `exploreSched_not_exhausted` (fuel at least the number of
  reached configurations), `exploreSched_search_of_not_exhausted` (a run that is not exhausted
  visits every reached configuration once and reports exactly the reached terminal ones, with
  pairwise distinct graphs), for every `ModelX`.
* For a `Model`: `exploreSched_spec_of_not_exhausted` and `exploreSched_spec` (the reported
  graphs are exactly the semantics), and the instances for `Model.sc`, `Model.p2p`,
  `Model.mix`.
* The executable pieces with point-to-point messages: `usableP2PB_iff`, `tieP2PC_eq`,
  `nextP2PC_eq`, `succP2PC_spec`, `exploreP2PC_spec`, `exploreP2PC_spec_of_not_exhausted`.
* `reachN_congr`: models that agree on the graphs of a program have the same search, for two
  schedulers, each of the class of its model, that agree on those graphs; `nextBy_congr`,
  `reachN_congr_nextBy`: the same thread order in both models meets these premises;
  `reachN_p2p_iff_sc`, `reachN_mix_iff_sc`, `reachN_mix_iff_p2p`, `reachN_mix_iff_fifo`.
  A single scheduler of both classes need not exist: the class quantifies over all graphs, and
  on a graph with foreign sends a blocking receive can be usable in one model and not in the
  other. `sendRecv`, `reachN_p2p_iff_sc_sendRecv`, `sendRecv_p2p_reaches_recv`: a program with
  a send and a blocking receive, and a configuration reached by the search with point-to-point
  messages in which the receive reads the send, obtained from the search under SC through the
  congruence.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-! ### Every `ModelX` -/

section AnyModel

variable [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

variable {M : ModelX Q} {P : Program Q} {tie : Tie Q} {next nextB : Graph Q → Option (Ev Q)}
  {consB : Graph Q → Bool} {tieB : Tie Q}

/-- The executable successor function of a scheduler is the `StepN`-successor set, without
duplicates, on reached configurations. -/
theorem succB_specR (hS : Sched M P next)
    (hcons : ∀ G : Graph Q, G.Supp → G.CoLoc → (consB G = true ↔ M.cons G))
    (htie : ∀ X : Graph Q, X.Supp → X.CoLoc → ∀ e, tieB X e = tie X e)
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) :
    SuccSpecR (StepN M tie next) (fun c => next c.G = none) (succB consB tieB nextB) :=
  fun _ hc => succB_spec_inv hS.schedSel hcons htie hnext (ReachN.invE hS.schedSel hc)

/-- Soundness of the explorer for every fuel: visited configurations are reached, reported ones
are terminal and have a graph in the semantics. -/
theorem exploreSched_sound (hS : Sched M P next)
    (hcons : ∀ G : Graph Q, G.Supp → G.CoLoc → (consB G = true ↔ M.cons G))
    (htie : ∀ X : Graph Q, X.Supp → X.CoLoc → ∀ e, tieB X e = tie X e)
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) {fuel : ℕ} :
    (∀ c ∈ (exploreX (succB consB tieB nextB) fuel).seen, ReachN M tie next c) ∧
      ∀ c ∈ (exploreX (succB consB tieB nextB) fuel).reported,
        ReachN M tie next c ∧ next c.G = none ∧ M.SemE P c.G := by
  obtain ⟨h1, h2⟩ := exploreR_sound (succB_specR hS hcons htie hnext) (fuel := fuel)
  exact ⟨h1, fun c hc => ⟨(h2 c hc).1, (h2 c hc).2, hS.reported_mem_semE (h2 c hc).1 (h2 c hc).2⟩⟩

/-- With a fuel of at least the number of reached configurations the run is not exhausted. -/
theorem exploreSched_not_exhausted (hS : Sched M P next) (hT : TieQ9E M tie) {k : ℕ}
    (hb : P.Bounded k)
    (hcons : ∀ G : Graph Q, G.Supp → G.CoLoc → (consB G = true ↔ M.cons G))
    (htie : ∀ X : Graph Q, X.Supp → X.CoLoc → ∀ e, tieB X e = tie X e)
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) {fuel : ℕ}
    (hfuel : {c | ReachN M tie next c}.ncard ≤ fuel) :
    (exploreX (succB consB tieB nextB) fuel).exhausted = false :=
  exploreR_not_exhausted (succB_specR hS hcons htie hnext) (hS.searchR hT hb)
    (hS.reach_finite hb) hfuel

/-- A run that is not exhausted visits every reached configuration once, with pairwise distinct
graphs, and reports exactly the reached configurations without next event. -/
theorem exploreSched_search_of_not_exhausted (hS : Sched M P next) (hT : TieQ9E M tie) {k : ℕ}
    (hb : P.Bounded k)
    (hcons : ∀ G : Graph Q, G.Supp → G.CoLoc → (consB G = true ↔ M.cons G))
    (htie : ∀ X : Graph Q, X.Supp → X.CoLoc → ∀ e, tieB X e = tie X e)
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) {fuel : ℕ}
    (hex : (exploreX (succB consB tieB nextB) fuel).exhausted = false) :
    ((exploreX (succB consB tieB nextB) fuel).reported.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreX (succB consB tieB nextB) fuel).reported ↔
        ReachN M tie next c ∧ next c.G = none) ∧
      ((exploreX (succB consB tieB nextB) fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreX (succB consB tieB nextB) fuel).seen ↔ ReachN M tie next c) := by
  obtain ⟨hsn, hsm, hrn, hrm⟩ :=
    exploreR_spec_of_not_exhausted (succB_specR hS hcons htie hnext) (hS.searchR hT hb) hex
  have hinj : ∀ x, ReachN M tie next x → ∀ y, ReachN M tie next y → x.G = y.G → x = y :=
    fun x hx y hy h => hS.eq_of_abs_eq hT hb hx hy h
  exact ⟨hrn.map_on fun x hx y hy h => hinj x ((hrm x).mp hx).1 y ((hrm y).mp hy).1 h, hrm,
    hsn.map_on fun x hx y hy h => hinj x ((hsm x).mp hx) y ((hsm y).mp hy) h, hsm⟩

end AnyModel

/-! ### Models with the write clause: the reported graphs are the semantics -/

section Model

variable [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

variable {M : Model Q} {P : Program Q} {tie : Tie Q} {next nextB : Graph Q → Option (Ev Q)}
  {consB : Graph Q → Bool} {tieB : Tie Q}

/-- **The explorer for every scheduler**, conditional on a completed run: the reported graphs
are pairwise distinct and are exactly the semantics; every reached configuration is visited
once. -/
theorem exploreSched_spec_of_not_exhausted (hS : Sched M.toModelX P next) (hT : TieQ9 M tie)
    {k : ℕ} (hb : P.Bounded k)
    (hcons : ∀ G : Graph Q, G.Supp → G.CoLoc → (consB G = true ↔ M.cons G))
    (htie : ∀ X : Graph Q, X.Supp → X.CoLoc → ∀ e, tieB X e = tie X e)
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) {fuel : ℕ}
    (hex : (exploreX (succB consB tieB nextB) fuel).exhausted = false) :
    ((exploreX (succB consB tieB nextB) fuel).reported.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreX (succB consB tieB nextB) fuel).reported ↔
        ReachN M.toModelX tie next c ∧ next c.G = none) ∧
      (∀ G, G ∈ (exploreX (succB consB tieB nextB) fuel).reported.map Config.G ↔ M.Sem P G) ∧
      ((exploreX (succB consB tieB nextB) fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreX (succB consB tieB nextB) fuel).seen ↔ ReachN M.toModelX tie next c) := by
  obtain ⟨hrn, hrm, hsn, hsm⟩ :=
    exploreSched_search_of_not_exhausted hS hT hb hcons htie hnext hex
  refine ⟨hrn, hrm, fun G => ?_, hsn, hsm⟩
  constructor
  · intro hG
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hG
    exact hS.reported_mem_sem ((hrm c).mp hc).1 ((hrm c).mp hc).2
  · intro hG
    obtain ⟨c, hc, hcG, hn⟩ := hS.complete hT hb hG
    exact List.mem_map.mpr ⟨c, (hrm c).mpr ⟨hc, hn⟩, hcG⟩

/-- **The explorer for every scheduler**: with a fuel of at least the number of reached
configurations the run completes, and the conclusions of `exploreSched_spec_of_not_exhausted`
hold. -/
theorem exploreSched_spec (hS : Sched M.toModelX P next) (hT : TieQ9 M tie) {k : ℕ}
    (hb : P.Bounded k)
    (hcons : ∀ G : Graph Q, G.Supp → G.CoLoc → (consB G = true ↔ M.cons G))
    (htie : ∀ X : Graph Q, X.Supp → X.CoLoc → ∀ e, tieB X e = tie X e)
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) {fuel : ℕ}
    (hfuel : {c | ReachN M.toModelX tie next c}.ncard ≤ fuel) :
    (exploreX (succB consB tieB nextB) fuel).exhausted = false ∧
      ((exploreX (succB consB tieB nextB) fuel).reported.map Config.G).Nodup ∧
      (∀ G, G ∈ (exploreX (succB consB tieB nextB) fuel).reported.map Config.G ↔ M.Sem P G) ∧
      ((exploreX (succB consB tieB nextB) fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreX (succB consB tieB nextB) fuel).seen ↔ ReachN M.toModelX tie next c) := by
  have hex := exploreSched_not_exhausted hS hT hb hcons htie hnext hfuel
  obtain ⟨h1, -, h3, h4, h5⟩ := exploreSched_spec_of_not_exhausted hS hT hb hcons htie hnext hex
  exact ⟨hex, h1, h3, h4, h5⟩

end Model

/-! ### Point-to-point messages: the executable pieces -/

section P2P

variable [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

theorem tieP2PC_eq (T : Sel Q) {X : Graph Q} (hS : X.Supp) (hC : X.CoLoc) (e : Ev Q) :
    tieP2PC T X e = tieOf Model.p2p T X e := by
  unfold tieP2PC tieOf Sel.pick Graph.cands
  congr 3
  apply Finset.filter_congr
  intro s _
  rw [Graph.consP2PB_iff (hS.add _ _ _ _) (hC.add _ _ _ _), consC_iff]
  exact Iff.rfl

theorem usableP2PB_iff {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) (e : Ev Q) :
    usableP2PB G e = true ↔ Model.p2p.Usable G e := by
  unfold usableP2PB Model.Usable
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (Graph.consP2PB_iff (hS.add _ _ _ _) (hC.add _ _ _ _)).mp h⟩
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (Graph.consP2PB_iff (hS.add _ _ _ _) (hC.add _ _ _ _)).mpr h⟩

theorem nextP2PC_eq (P : Program Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) :
    nextP2PC P G = Model.p2p.nextP P G := by
  unfold nextP2PC availP2PC Model.nextP Model.availM
  congr 1
  apply List.filterMap_congr
  intro t _
  congr 1
  funext e
  rw [Bool.eq_iff_iff, usableP2PB_iff hS hC, @decide_eq_true_iff _ (Classical.propDecidable _)]

/-- The executable successor function with point-to-point messages is the `StepX`-successor
set, without duplicates, on reachable configurations. -/
theorem succP2PC_spec (T : Sel Q) {P : Program Q} :
    SuccSpec Model.p2p (tieOf Model.p2p T) P (succP2PC T P) := fun _ hc =>
  succB_spec_inv (N := (Model.p2p : Model Q).toModelX) (sch := Model.p2p.nextP P)
    (tie := tieOf Model.p2p T) (schedSel_nextP _ P)
    (fun _ hS hC => Graph.consP2PB_iff hS hC) (fun _ hS hC e => tieP2PC_eq T hS hC e)
    (fun _ hS hC => nextP2PC_eq P hS hC) hc.sound

/-- The explorer with point-to-point messages: with a fuel of at least the number of reachable
configurations, the run completes, reports pairwise distinct graphs, exactly the semantics, and
visits every reachable configuration once. -/
theorem exploreP2PC_spec (T : Sel Q) {P : Program Q} {k : ℕ} (hb : P.Bounded k) {fuel : ℕ}
    (hfuel : {c | ReachX Model.p2p (tieOf Model.p2p T) P c}.ncard ≤ fuel) :
    (exploreP2PC T P fuel).exhausted = false ∧
      ((exploreP2PC T P fuel).reported.map Config.G).Nodup ∧
      (∀ G, G ∈ (exploreP2PC T P fuel).reported.map Config.G ↔ Model.p2p.Sem P G) ∧
      ((exploreP2PC T P fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreP2PC T P fuel).seen ↔ ReachX Model.p2p (tieOf Model.p2p T) P c) :=
  exploreX_spec (succP2PC_spec T) (tieQ9_tieOf _ T) hb hfuel

theorem exploreP2PC_spec_of_not_exhausted (T : Sel Q) {P : Program Q} {k : ℕ}
    (hb : P.Bounded k) {fuel : ℕ} (hex : (exploreP2PC T P fuel).exhausted = false) :
    ((exploreP2PC T P fuel).reported.map Config.G).Nodup ∧
      (∀ G, G ∈ (exploreP2PC T P fuel).reported.map Config.G ↔ Model.p2p.Sem P G) ∧
      ((exploreP2PC T P fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreP2PC T P fuel).seen ↔ ReachX Model.p2p (tieOf Model.p2p T) P c) ∧
      (∀ c, c ∈ (exploreP2PC T P fuel).reported ↔
        ReachX Model.p2p (tieOf Model.p2p T) P c ∧ Model.p2p.nextP P c.G = none) :=
  exploreX_spec_of_not_exhausted (succP2PC_spec T) (tieQ9_tieOf _ T) hb hex

end P2P

/-! ### The instances: SC, point-to-point, mixed messages -/

section Inst

variable [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

variable {P : Program Q} {next nextB : Graph Q → Option (Ev Q)}

/-- The explorer under SC for every scheduler. -/
theorem exploreSchedSC_spec_of_not_exhausted (T : Sel Q)
    (hS : Sched (Model.sc : Model Q).toModelX P next)
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) {k : ℕ} (hb : P.Bounded k)
    {fuel : ℕ} (hex : (exploreX (succB Graph.consSCB (tieC T) nextB) fuel).exhausted = false) :
    let R := exploreX (succB Graph.consSCB (tieC T) nextB) fuel
    (R.reported.map Config.G).Nodup ∧
      (∀ c, c ∈ R.reported ↔ ReachN Model.sc.toModelX (tieOf Model.sc T) next c ∧ next c.G = none) ∧
      (∀ G, G ∈ R.reported.map Config.G ↔ Model.sc.Sem P G) ∧
      (R.seen.map Config.G).Nodup ∧
      (∀ c, c ∈ R.seen ↔ ReachN Model.sc.toModelX (tieOf Model.sc T) next c) :=
  exploreSched_spec_of_not_exhausted hS (tieQ9_tieOf (Model.sc : Model Q) T) hb
    (fun _ hS hC => Graph.consSCB_iff hS hC) (fun _ hS hC e => tieC_eq T hS hC e) hnext hex

/-- The explorer with point-to-point messages for every scheduler. -/
theorem exploreSchedP2P_spec_of_not_exhausted (T : Sel Q)
    (hS : Sched (Model.p2p : Model Q).toModelX P next)
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) {k : ℕ} (hb : P.Bounded k)
    {fuel : ℕ}
    (hex : (exploreX (succB (fun G => G.consP2PB) (tieP2PC T) nextB) fuel).exhausted = false) :
    let R := exploreX (succB (fun G => G.consP2PB) (tieP2PC T) nextB) fuel
    (R.reported.map Config.G).Nodup ∧
      (∀ c, c ∈ R.reported ↔ ReachN Model.p2p.toModelX (tieOf Model.p2p T) next c ∧ next c.G = none) ∧
      (∀ G, G ∈ R.reported.map Config.G ↔ Model.p2p.Sem P G) ∧
      (R.seen.map Config.G).Nodup ∧
      (∀ c, c ∈ R.seen ↔ ReachN Model.p2p.toModelX (tieOf Model.p2p T) next c) :=
  exploreSched_spec_of_not_exhausted hS (tieQ9_tieOf (Model.p2p : Model Q) T) hb
    (fun _ hS hC => Graph.consP2PB_iff hS hC) (fun _ hS hC e => tieP2PC_eq T hS hC e) hnext hex

/-- The explorer with mixed messages for every scheduler. -/
theorem exploreSchedMix_spec_of_not_exhausted (T : Sel Q)
    (hS : Sched (Model.mix : Model Q).toModelX P next)
    (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = next G) {k : ℕ} (hb : P.Bounded k)
    {fuel : ℕ}
    (hex : (exploreX (succB (fun G => G.consMixB) (tieMixC T) nextB) fuel).exhausted = false) :
    let R := exploreX (succB (fun G => G.consMixB) (tieMixC T) nextB) fuel
    (R.reported.map Config.G).Nodup ∧
      (∀ c, c ∈ R.reported ↔ ReachN Model.mix.toModelX (tieOf Model.mix T) next c ∧ next c.G = none) ∧
      (∀ G, G ∈ R.reported.map Config.G ↔ Model.mix.Sem P G) ∧
      (R.seen.map Config.G).Nodup ∧
      (∀ c, c ∈ R.seen ↔ ReachN Model.mix.toModelX (tieOf Model.mix T) next c) :=
  exploreSched_spec_of_not_exhausted hS (tieQ9_tieOf (Model.mix : Model Q) T) hb
    (fun _ hS hC => Graph.consMixB_iff hS hC) (fun _ hS hC e => tieMixC_eq T hS hC e) hnext hex

end Inst

/-! ### Models that agree: the same search -/

section Congr

variable {M₁ M₂ : Model Q} (A : Ev Q → Prop)

/-- The first available event in a thread order is the same in two models that agree on the
graphs whose events satisfy `A`, on such a graph (`nextP_congr` for every thread order). -/
theorem nextBy_congr (hcons : ∀ H : Graph Q, (∀ a ∈ H.events, A a) → (M₁.cons H ↔ M₂.cons H))
    {P : Program Q} (hnext : ∀ (G : Graph Q) t e, P.nextEv G t = some e → A e)
    (σ : Graph Q → List Tid) {G : Graph Q} (hG : ∀ a ∈ G.events, A a) :
    M₁.toModelX.nextBy P σ G = M₂.toModelX.nextBy P σ G := by
  unfold ModelX.nextBy
  congr 1
  apply List.filterMap_congr
  intro t _
  cases hn : P.nextEv G t with
  | none => rfl
  | some e =>
    have h : M₁.toModelX.Usable G e ↔ M₂.toModelX.Usable G e :=
      usable_congr A hcons hG (hnext G t e hn)
    by_cases hu : M₂.toModelX.Usable G e
    · simp [Option.filter, hu, h.mpr hu]
    · simp [Option.filter, hu, mt h.mp hu]

/-- **Models that agree on the graphs of a program have the same search**: if `A` holds for every
event the program can produce, the two consistency predicates agree on graphs whose events
satisfy `A`, and two schedulers, each of the class of its model, agree on those graphs, then the
two searches reach the same configurations. -/
theorem reachN_congr (T : Sel Q) {P : Program Q}
    (hcons : ∀ H : Graph Q, (∀ a ∈ H.events, A a) → (M₁.cons H ↔ M₂.cons H))
    (hnext : ∀ (G : Graph Q) t e, P.nextEv G t = some e → A e)
    (hexec : ∀ G : Graph Q, P.Exec G → ∀ a ∈ G.events, A a)
    {next₁ next₂ : Graph Q → Option (Ev Q)} (hS₁ : Sched M₁.toModelX P next₁)
    (hS₂ : Sched M₂.toModelX P next₂)
    (hagree : ∀ G : Graph Q, (∀ a ∈ G.events, A a) → next₁ G = next₂ G) {c : Config Q} :
    ReachN M₁.toModelX (tieOf M₁ T) next₁ c ↔ ReachN M₂.toModelX (tieOf M₂ T) next₂ c := by
  have hstep : ∀ {M₁ M₂ : Model Q} {n₁ n₂ : Graph Q → Option (Ev Q)} {c d : Config Q},
      Sched M₁.toModelX P n₁ →
      (∀ H : Graph Q, (∀ a ∈ H.events, A a) → (M₁.cons H ↔ M₂.cons H)) →
      (∀ G : Graph Q, (∀ a ∈ G.events, A a) → n₁ G = n₂ G) → P.Exec c.G →
      StepN M₁.toModelX (tieOf M₁ T) n₁ c d → StepN M₂.toModelX (tieOf M₂ T) n₂ c d := by
    intro M₁ M₂ n₁ n₂ c d hS hc hag hE hs
    have hA := hexec _ hE
    exact stepN_congr A (hag _ hA) hc (fun X x hX hx => tieOf_congr A hc T hX hx) hA
      (fun e he => by
        obtain ⟨t, -, ht, -⟩ := ModelX.mem_availM_iff'.mp (hS.avail _ e he)
        exact hnext _ t e ht) hs
  constructor
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail hr hs ih => exact ih.tail (hstep hS₁ hcons hagree (hS₁.sound hr).exec hs)
  · intro h
    induction h with
    | refl => exact ReflTransGen.refl
    | tail hr hs ih =>
      exact ih.tail (hstep hS₂ (fun H hH => (hcons H hH).symm)
        (fun G hG => (hagree G hG).symm) (hS₂.sound hr).exec hs)

/-- The premises of `reachN_congr` hold for the same thread order in both models: the two
searches with the first available event in any permutation of the threads reach the same
configurations. -/
theorem reachN_congr_nextBy (T : Sel Q) {P : Program Q}
    (hcons : ∀ H : Graph Q, (∀ a ∈ H.events, A a) → (M₁.cons H ↔ M₂.cons H))
    (hnext : ∀ (G : Graph Q) t e, P.nextEv G t = some e → A e)
    (hexec : ∀ G : Graph Q, P.Exec G → ∀ a ∈ G.events, A a)
    {σ : Graph Q → List Tid} (hσ : ∀ G, (σ G).Perm P.threads) {c : Config Q} :
    ReachN M₁.toModelX (tieOf M₁ T) (M₁.toModelX.nextBy P σ) c ↔
      ReachN M₂.toModelX (tieOf M₂ T) (M₂.toModelX.nextBy P σ) c :=
  reachN_congr A T hcons hnext hexec (sched_nextBy hσ) (sched_nextBy hσ)
    fun _ hG => nextBy_congr A hcons hnext σ hG

end Congr

variable {P : Program Q} {next₁ next₂ : Graph Q → Option (Ev Q)}

/-- For a program without point-to-point sends, the searches with point-to-point messages and
under SC reach the same configurations, for two schedulers of the two classes that agree on the
graphs without point-to-point sends. -/
theorem reachN_p2p_iff_sc (T : Sel Q) (hP : P.NoP2P) (hS₁ : Sched Model.p2p.toModelX P next₁)
    (hS₂ : Sched Model.sc.toModelX P next₂)
    (hagree : ∀ G : Graph Q, (∀ a ∈ G.events, ¬ a.SendOf .p2p) → next₁ G = next₂ G)
    {c : Config Q} :
    ReachN Model.p2p.toModelX (tieOf Model.p2p T) next₁ c ↔
      ReachN Model.sc.toModelX (tieOf Model.sc T) next₂ c :=
  reachN_congr (fun a => ¬ a.SendOf .p2p) T (fun _ hH => consP2P_iff_sc hH)
    (fun _ _ _ h => hP.not_nextEv h) (fun _ hE => hP.not_exec hE) hS₁ hS₂ hagree

/-- Without `p2p` and `cd` sends, `Model.mix` and `Model.sc` have the same search, for two
schedulers of the two classes that agree on the graphs without such sends. -/
theorem reachN_mix_iff_sc (T : Sel Q) (hp : P.NoSendOf .p2p) (hc : P.NoSendOf .cd)
    (hS₁ : Sched Model.mix.toModelX P next₁) (hS₂ : Sched Model.sc.toModelX P next₂)
    (hagree : ∀ G : Graph Q, (∀ a ∈ G.events, ¬ a.SendOf .p2p ∧ ¬ a.SendOf .cd) →
      next₁ G = next₂ G) {c : Config Q} :
    ReachN Model.mix.toModelX (tieOf Model.mix T) next₁ c ↔
      ReachN Model.sc.toModelX (tieOf Model.sc T) next₂ c :=
  reachN_congr (fun a => ¬ a.SendOf .p2p ∧ ¬ a.SendOf .cd) T (fun _ hH => consMix_iff_sc hH)
    (fun _ _ _ h => ⟨hp.not_nextEv h, hc.not_nextEv h⟩)
    (fun _ hE a ha => ⟨hp.not_exec hE a ha, hc.not_exec hE a ha⟩) hS₁ hS₂ hagree

/-- Without `cd` sends, `Model.mix` and `Model.p2p` have the same search, for two schedulers of
the two classes that agree on the graphs without `cd` sends. -/
theorem reachN_mix_iff_p2p (T : Sel Q) (hc : P.NoSendOf .cd)
    (hS₁ : Sched Model.mix.toModelX P next₁) (hS₂ : Sched Model.p2p.toModelX P next₂)
    (hagree : ∀ G : Graph Q, (∀ a ∈ G.events, ¬ a.SendOf .cd) → next₁ G = next₂ G)
    {c : Config Q} :
    ReachN Model.mix.toModelX (tieOf Model.mix T) next₁ c ↔
      ReachN Model.p2p.toModelX (tieOf Model.p2p T) next₂ c :=
  reachN_congr (fun a => ¬ a.SendOf .cd) T (fun _ hH => consMix_iff_p2p hH)
    (fun _ _ _ h => hc.not_nextEv h) (fun _ hE => hc.not_exec hE) hS₁ hS₂ hagree

/-- With `cd` sends only, `Model.mix` and `Model.fifo` have the same search, for two schedulers
of the two classes that agree on the graphs with `cd` sends only. -/
theorem reachN_mix_iff_fifo (T : Sel Q) (ha : P.NoSendOf .asyn) (hp : P.NoSendOf .p2p)
    (hm : P.NoSendOf .mbox) (hS₁ : Sched Model.mix.toModelX P next₁)
    (hS₂ : Sched Model.fifo.toModelX P next₂)
    (hagree : ∀ G : Graph Q,
      (∀ a ∈ G.events, ¬ a.SendOf .asyn ∧ ¬ a.SendOf .p2p ∧ ¬ a.SendOf .mbox) →
      next₁ G = next₂ G) {c : Config Q} :
    ReachN Model.mix.toModelX (tieOf Model.mix T) next₁ c ↔
      ReachN Model.fifo.toModelX (tieOf Model.fifo T) next₂ c :=
  reachN_congr (fun a => ¬ a.SendOf .asyn ∧ ¬ a.SendOf .p2p ∧ ¬ a.SendOf .mbox) T
    (fun _ hH => consMix_iff_fifo hH)
    (fun _ _ _ h => ⟨ha.not_nextEv h, hp.not_nextEv h, hm.not_nextEv h⟩)
    (fun _ hE a h' => ⟨ha.not_exec hE a h', hp.not_exec hE a h', hm.not_exec hE a h'⟩)
    hS₁ hS₂ hagree

/-! ### A program with a send and a blocking receive -/

/-- Thread `0` performs a blocking asynchronous receive; thread `1` sends `1` to thread `0`. -/
def sendRecv : Program Must.VPred where
  threads := [0, 1]
  nodup := by decide
  step t u :=
    if u = [] then
      if t = 0 then some (.msg (.recv ⟨.asyn, true⟩ .any))
      else if t = 1 then some (.msg (.send .asyn 0 1)) else none
    else none
  init := fun _ => 0
  step_none t ht := by
    have h0 : t ≠ 0 := by rintro rfl; simp at ht
    have h1 : t ≠ 1 := by rintro rfl; simp at ht
    simp [h0, h1]
  stop t u l _ _ := by simp
  nd_ne t u S h := by
    split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h
    · cases h

theorem sendRecv_bounded : sendRecv.Bounded 1 := by
  intro t u hu
  have hne : u ≠ [] := by rintro rfl; simp at hu
  simp [sendRecv, hne]

theorem sendRecv_noP2P : sendRecv.NoP2P := by
  intro t u d v h
  dsimp only [sendRecv] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h
  · cases h

/-- The receive of `sendRecv`. -/
def sendRecvR : Ev Must.VPred := ⟨0, 0, .msg (.recv ⟨.asyn, true⟩ .any)⟩

/-- The send of `sendRecv`. -/
def sendRecvS : Ev Must.VPred := ⟨1, 0, .msg (.send .asyn 0 1)⟩

/-- The congruence for `sendRecv`: the first available event in thread order, in each model,
gives the same search under point-to-point messages and under SC. On graphs with foreign sends
the receive can be usable in one model and not in the other, so no single scheduler is of both
classes; the two schedulers agree on the graphs without point-to-point sends. -/
theorem reachN_p2p_iff_sc_sendRecv (T : Sel Must.VPred) {c : Config Must.VPred} :
    ReachN Model.p2p.toModelX (tieOf Model.p2p T) (Model.p2p.toModelX.nextBy sendRecv
        fun _ => sendRecv.threads) c ↔
      ReachN Model.sc.toModelX (tieOf Model.sc T) (Model.sc.toModelX.nextBy sendRecv
        fun _ => sendRecv.threads) c :=
  reachN_congr_nextBy (fun a => ¬ a.SendOf .p2p) T (fun _ hH => consP2P_iff_sc hH)
    (fun _ _ _ h => sendRecv_noP2P.not_nextEv h) (fun _ hE => sendRecv_noP2P.not_exec hE)
    (fun _ => List.Perm.refl _)

/-- The run of the explorer under SC on `sendRecv` completes and reports a configuration in
which the receive reads the send (evaluated in the kernel). -/
theorem sendRecv_run : (exploreXC .least sendRecv 100).exhausted = false ∧
    ∃ c ∈ (exploreXC .least sendRecv 100).reported, c.G.rf sendRecvR = some (.snd sendRecvS) := by
  decide +kernel

/-- **The congruence applies after a step of the receive**: the search with point-to-point
messages and the thread-order scheduler reaches a configuration in which the receive of
`sendRecv` reads its send. -/
theorem sendRecv_p2p_reaches_recv :
    ∃ c, ReachN Model.p2p.toModelX (tieOf Model.p2p .least) (Model.p2p.toModelX.nextBy sendRecv
        fun _ => sendRecv.threads) c ∧ c.G.rf sendRecvR = some (.snd sendRecvS) := by
  obtain ⟨hex, c, hc, hrf⟩ := sendRecv_run
  have hr := (((exploreXC_spec_of_not_exhausted .least sendRecv_bounded hex).2.2.2.2 c).mp hc).1
  exact ⟨c, (reachN_p2p_iff_sc_sendRecv .least).mpr hr, hrf⟩

end Mixed.Pf
