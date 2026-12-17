import Mazurkiewicz.Mixed.Proof.MixModel

/-!
# Mixed with ordered messages per model: the searches and the explorers

* The search theorems for `Model.mix` (soundness, completeness, uniqueness, termination) as
  instances of the generic theorems.
* `porfGB_iff`, `consMixB_iff`: the executable test decides `ConsMix` on supported, `co`-located
  graphs; the executable explorer `exploreMixC` and its specification.
* Exclusive accesses: `mixX P` (`ConsMix` and atomicity) as a `ModelX`, its write clauses
  (`mixX_extensible`, `mixX_exclExtensible`: the placement of `scX` keeps the order conditions,
  `Graph.ConsMix.addAt`), the search theorems with the mate rule, and the executable explorer
  `exploreMixEC` with its specification.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-! ### The search -/

section Search

variable {P : Program Q} {n : ℕ}

theorem mix_tieOK (T : Sel Q) : TieQ9 Model.mix (tieOf Model.mix T) := tieQ9_tieOf _ T

/-- **Soundness**: a reachable configuration without next event is in the semantics. -/
theorem mix_sound (T : Sel Q) {c : Config Q} (h : ReachX Model.mix (tieOf Model.mix T) P c)
    (hn : Model.mix.nextP P c.G = none) : Model.mix.Sem P c.G :=
  reported_mem_semX h hn

/-- **Completeness**: for a bounded program, every graph of the semantics is the graph of a
reachable configuration without next event. -/
theorem mix_complete (T : Sel Q) (hb : P.Bounded n) {G : Graph Q} (hG : Model.mix.Sem P G) :
    ∃ c, ReachX Model.mix (tieOf Model.mix T) P c ∧ c.G = G ∧ Model.mix.nextP P c.G = none :=
  completeX (mix_tieOK T) hb hG

theorem mix_reported_iff_sem (T : Sel Q) (hb : P.Bounded n) {G : Graph Q} :
    (∃ c, ReachX Model.mix (tieOf Model.mix T) P c ∧ Model.mix.nextP P c.G = none ∧ c.G = G) ↔
      Model.mix.Sem P G :=
  reported_iff_semX (mix_tieOK T) hb

/-- **Uniqueness**: two step sequences from the initial configuration ending in the same graph
are equal. -/
theorem mix_optimality (T : Sel Q) (hb : P.Bounded n) {S₁ S₂ : List (Config Q)}
    {c₁ c₂ : Config Q} (h₁ : StepSeq Model.mix (tieOf Model.mix T) P Config.init S₁ c₁)
    (h₂ : StepSeq Model.mix (tieOf Model.mix T) P Config.init S₂ c₂) (hG : c₁.G = c₂.G) :
    S₁ = S₂ ∧ c₁ = c₂ :=
  optimalityX (mix_tieOK T) hb h₁ h₂ hG

theorem mix_eq_of_abs_eq (T : Sel Q) (hb : P.Bounded n) {c₁ c₂ : Config Q}
    (h₁ : ReachX Model.mix (tieOf Model.mix T) P c₁)
    (h₂ : ReachX Model.mix (tieOf Model.mix T) P c₂) (hG : c₁.G = c₂.G) : c₁ = c₂ :=
  ReachX.eq_of_abs_eq (mix_tieOK T) hb h₁ h₂ hG

/-- **Termination**: finitely many reachable configurations, and no infinite step sequence. -/
theorem mix_reach_finite (T : Sel Q) (hb : P.Bounded n) :
    {c : Config Q | ReachX Model.mix (tieOf Model.mix T) P c}.Finite :=
  reachX_finite (mix_tieOK T) hb

theorem mix_wf (T : Sel Q) (hb : P.Bounded n) :
    WellFounded (fun b a : {c : Config Q // ReachX Model.mix (tieOf Model.mix T) P c} =>
      StepX Model.mix (tieOf Model.mix T) P a.1 b.1) :=
  stepX_wf (mix_tieOK T) hb

end Search

/-! ### The executable test -/

variable [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

namespace Graph

variable {G : Graph Q}

theorem porfL_iff {L : List (Ev Q)} (hL : ∀ y, y ∈ G.events ↔ y ∈ L) (a b : Ev Q) :
    G.porfL L a b = true ↔ G.porf a b := by
  unfold porfL
  rw [Condpor.Targets.reachNF_eq,
    Maz.reachN_iff _ _ (fun x y h => (hL y).mp (porfStep_target (of_decide_eq_true h)))]
  have : (fun x y => decide (G.porfStep x y) = true) = G.porfStep := by
    funext x y; exact propext decide_eq_true_iff
  rw [this]
  rfl

theorem porfGB_iff (a b : Ev Q) : G.porfGB a b = true ↔ G.porf a b := by
  obtain ⟨L, hL⟩ := Quotient.exists_rep G.events.val
  have hL' : (L : Multiset (Ev Q)) = G.events.val := hL
  have hm : ∀ e, e ∈ G.events ↔ e ∈ L := fun e => by
    rw [← Finset.mem_val, ← hL', Multiset.mem_coe]
  have : G.porfGB a b = G.porfL L a b := by
    unfold porfGB
    rw [← hL']
    rfl
  rw [this, porfL_iff hm]

theorem soCDB_iff (a b : Ev Q) : G.soCDB a b = true ↔ G.soCD a b := by
  unfold soCDB soCD
  rw [Bool.and_eq_true, decide_eq_true_iff, porfGB_iff, and_assoc]

theorem condBCD_iff : G.CondBCD ↔ G.CondB G.soCD := by
  unfold CondBCD CondB
  simp only [soCDB_iff]
  constructor
  · intro h s' hs' s hs r hr ⟨h1, h2, h3, h4⟩
    exact h s' hs' s hs r hr ⟨h3, h2, h4, h1⟩
  · intro h s' hs' s hs r hr ⟨h1, h2, h3, h4⟩
    exact h s' hs' s hs r hr ⟨h4, h2, h1, h3⟩

theorem condCCD_iff : G.CondCCD ↔ G.CondC G.soCD := by
  unfold CondCCD CondC
  simp only [soCDB_iff]
  constructor
  · intro h r hr q hq s' hs' s hs ⟨h0, h1, h2, h3, h4, h5⟩
    exact h r hr q hq s' hs' s hs ⟨h0, h1, h4, h3, h5, h2⟩
  · intro h r hr q hq s' hs' s hs ⟨h0, h1, h2, h3, h4, h5⟩
    exact h r hr q hq s' hs' s hs ⟨h0, h1, h5, h3, h2, h4⟩

/-- The executable test decides `ConsMix` on supported, `co`-located graphs (the conditions of a
model are tested only if the graph has a send of that model). -/
theorem consMixB_iff (hS : G.Supp) (hC : G.CoLoc) : G.consMixB = true ↔ G.ConsMix := by
  have hP : (¬ ∃ a ∈ G.events, a.SendOf .p2p) → G.P2P := fun h =>
    bc_of_none fun a ha _ _ hab => h ⟨a, ha, hab.1⟩
  have hD : (¬ ∃ a ∈ G.events, a.SendOf .cd) → G.CD := fun h =>
    bc_of_none fun a ha _ _ hab => h ⟨a, ha, hab.1⟩
  have hCD : (G.CondBCD ∧ G.CondCCD) ↔ G.CD := by
    unfold CD
    rw [condBCD_iff, condCCD_iff]
  unfold consMixB ConsMix
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, consSCB_iff hS hC, hCD]
  constructor
  · rintro ⟨⟨h0, h1⟩, h2⟩
    exact ⟨h0, h1.elim hP id, h2.elim hD id⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⟨h0, Or.inr h1⟩, Or.inr h2⟩

end Graph

/-! ### The executable explorer -/

section Exec

theorem tieMixC_eq (T : Sel Q) {X : Graph Q} (hS : X.Supp) (hC : X.CoLoc) (e : Ev Q) :
    tieMixC T X e = tieOf Model.mix T X e := by
  unfold tieMixC tieOf Sel.pick Graph.cands
  congr 3
  apply Finset.filter_congr
  intro s _
  rw [Graph.consMixB_iff (hS.add _ _ _ _) (hC.add _ _ _ _), consC_iff]
  exact Iff.rfl

theorem usableMixB_iff {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) (e : Ev Q) :
    usableGB (fun G => G.consMixB) G e = true ↔ Model.mix.Usable G e := by
  unfold usableGB Model.Usable
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (Graph.consMixB_iff (hS.add _ _ _ _) (hC.add _ _ _ _)).mp h⟩
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (Graph.consMixB_iff (hS.add _ _ _ _) (hC.add _ _ _ _)).mpr h⟩

theorem nextMixC_eq (P : Program Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) :
    nextMixC P G = Model.mix.nextP P G := by
  unfold nextMixC nextGC Model.nextP Model.availM
  congr 1
  apply List.filterMap_congr
  intro t _
  congr 1
  funext e
  rw [Bool.eq_iff_iff, usableMixB_iff hS hC, @decide_eq_true_iff _ (Classical.propDecidable _)]

/-- The executable successor function is duplicate-free and is the `StepX`-successor set, on
reachable configurations. -/
theorem succMixC_spec (T : Sel Q) {P : Program Q} :
    SuccSpec Model.mix (tieOf Model.mix T) P (succMixC T P) := fun _ hc =>
  succB_spec_inv (N := (Model.mix : Model Q).toModelX) (sch := Model.mix.nextP P)
    (tie := tieOf Model.mix T) (schedSel_nextP _ P)
    (fun _ hS hC => Graph.consMixB_iff hS hC) (fun _ hS hC e => tieMixC_eq T hS hC e)
    (fun _ hS hC => nextMixC_eq P hS hC) hc.sound

/-- **The specification of the executable explorer**: with a fuel of at least the number of
reachable configurations, the run completes, reports pairwise distinct graphs, exactly the
semantics, and visits every reachable configuration once. -/
theorem exploreMixC_spec (T : Sel Q) {P : Program Q} {k : ℕ} (hb : P.Bounded k) {fuel : ℕ}
    (hfuel : {c | ReachX Model.mix (tieOf Model.mix T) P c}.ncard ≤ fuel) :
    (exploreMixC T P fuel).exhausted = false ∧
      ((exploreMixC T P fuel).reported.map Config.G).Nodup ∧
      (∀ G, G ∈ (exploreMixC T P fuel).reported.map Config.G ↔ Model.mix.Sem P G) ∧
      ((exploreMixC T P fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreMixC T P fuel).seen ↔ ReachX Model.mix (tieOf Model.mix T) P c) :=
  exploreX_spec (succMixC_spec T) (mix_tieOK T) hb hfuel

theorem exploreMixC_sound (T : Sel Q) {P : Program Q} {fuel : ℕ} :
    (∀ x ∈ (exploreMixC T P fuel).seen, ReachX Model.mix (tieOf Model.mix T) P x) ∧
      ∀ x ∈ (exploreMixC T P fuel).reported, Model.mix.Sem P x.G :=
  exploreX_sound (succMixC_spec T)

theorem exploreMixC_spec_of_not_exhausted (T : Sel Q) {P : Program Q} {k : ℕ}
    (hb : P.Bounded k) {fuel : ℕ} (hex : (exploreMixC T P fuel).exhausted = false) :
    ((exploreMixC T P fuel).reported.map Config.G).Nodup ∧
      (∀ G, G ∈ (exploreMixC T P fuel).reported.map Config.G ↔ Model.mix.Sem P G) ∧
      ((exploreMixC T P fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreMixC T P fuel).seen ↔ ReachX Model.mix (tieOf Model.mix T) P c) ∧
      (∀ c, c ∈ (exploreMixC T P fuel).reported ↔
        ReachX Model.mix (tieOf Model.mix T) P c ∧ Model.mix.nextP P c.G = none) :=
  exploreX_spec_of_not_exhausted (succMixC_spec T) (mix_tieOK T) hb hex

/-- The number of graphs of the semantics is the number of reports of a run that is not
exhausted. -/
theorem semMix_ncard_of_run (T : Sel Q) {P : Program Q} {k : ℕ} (hb : P.Bounded k) {fuel N : ℕ}
    (h : (exploreMixC T P fuel).exhausted = false ∧ (exploreMixC T P fuel).reported.length = N) :
    {G | Model.mix.Sem P G}.ncard = N := by
  classical
  obtain ⟨hnd, hsem, -⟩ := exploreMixC_spec_of_not_exhausted T hb h.1
  have hset : {G | Model.mix.Sem P G} =
      (((exploreMixC T P fuel).reported.map Config.G).toFinset : Set (Graph Q)) := by
    ext G
    simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset]
    exact (hsem G).symm
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map, h.2]

end Exec

/-! ### Exclusive accesses -/

section Excl

/-- **SC with ordered messages per model and atomicity**, as a `ModelX`. -/
noncomputable def mixX (P : XProg Q) : ModelX Q where
  cons := consMixX P
  wf := fun _ h => h.1.1.1
  empty := ⟨(Model.mix : Model Q).empty, ((scX P).empty).2⟩
  prefixClosed := fun G E hG hE =>
    ⟨(Model.mix : Model Q).prefixClosed G E hG.1 hE, atomic_restrict hG.2 hE⟩
  ext_send := fun G e hG hidx hS =>
    ⟨(Model.mix : Model Q).ext_send G e hG.1 hidx hS,
      ((scX P).ext_send G e ⟨hG.1.1, hG.2⟩ hidx hS).2⟩
  ext_loc := fun G e hG hidx hL =>
    ⟨(Model.mix : Model Q).ext_loc G e hG.1 hidx hL,
      ((scX P).ext_loc G e ⟨hG.1.1, hG.2⟩ hidx hL).2⟩
  ext_nd := fun G e v hG hidx hN hv =>
    ⟨(Model.mix : Model Q).ext_nd G e v hG.1 hidx hN hv,
      ((scX P).ext_nd G e v ⟨hG.1.1, hG.2⟩ hidx hN hv).2⟩
  ext_bot := fun G e hG hidx hNB =>
    ⟨(Model.mix : Model Q).ext_bot G e hG.1 hidx hNB,
      ((scX P).ext_bot G e ⟨hG.1.1, hG.2⟩ hidx hNB).2⟩
  ext_recvB := fun G e hG hidx hB => by
    rcases (Model.mix : Model Q).ext_recvB G e hG.1 hidx hB with ⟨s, hs, hc⟩ | h
    · exact Or.inl ⟨s, hs, hc, atomic_add hG.1.1.1 hG.2 hidx fun _ h =>
        h.2.2.2.2.2.1.not_isRecv hB.isRecv⟩
    · exact Or.inr h
  ext_read := fun G e x hG hidx hR =>
    ⟨(Model.mix : Model Q).ext_read G e x hG.1 hidx hR,
      ((scX P).ext_read G e x ⟨hG.1.1, hG.2⟩ hidx hR).2⟩

/-- `mixX` satisfies the write clauses. -/
theorem mixX_extensible (P : XProg Q) : ExtensibleE P (mixX P) where
  ext_write := fun G e x hG hE hc hn hx hex =>
    ⟨(Model.mix : Model Q).ext_write G e x hc.1 (P.idx_of_nextEv hn) hx,
      ((scX_extensible P).ext_write G e x hG hE ⟨hc.1.1, hc.2⟩ hn hx hex).2⟩
  ext_wex := fun G r e x hG hE hc hm hx hmax =>
    ⟨(Model.mix : Model Q).ext_write G e x hc.1 (P.idx_of_nextEv hm.2.2.2.2.1) hx,
      ((scX_extensible P).ext_wex G r e x hG hE ⟨hc.1.1, hc.2⟩ hm hx hmax).2⟩

/-- `mixX` satisfies exclusive-write extensibility: the place of `scX` keeps the order
conditions. -/
theorem mixX_exclExtensible (P : XProg Q) : ExclExtensibleE P (mixX P) := by
  intro G r e x s hG hE hc hm hx hrs hfree
  obtain ⟨wp, hv, hc'⟩ := scX_exclExtensible P G r e x s hG hE ⟨hc.1.1, hc.2⟩ hm hx hrs hfree
  exact ⟨wp, hv, hc.1.addAt (P.idx_of_nextEv hm.2.2.2.2.1) hc'.1, hc'.2⟩

variable {P : XProg Q} {n : ℕ}

/-- **Soundness** with exclusive accesses. -/
theorem mixX_sound (T : Sel Q) {c : Config Q} (h : ReachE (mixX P) (tieOfX (mixX P) T) P c)
    (hn : (mixX P).nextE P c.G = none) : (mixX P).SemE P.toProgram c.G :=
  reported_mem_semE h hn

/-- **Completeness** with exclusive accesses. -/
theorem mixX_complete (T : Sel Q) (hb : P.Bounded n) {G : Graph Q}
    (hG : (mixX P).SemE P.toProgram G) :
    ∃ c, ReachE (mixX P) (tieOfX (mixX P) T) P c ∧ c.G = G ∧ (mixX P).nextE P c.G = none :=
  completeE (tieQ9E_tieOfX _ T) hb (mixX_extensible P) hG

/-- **Uniqueness** with exclusive accesses. -/
theorem mixX_optimality (T : Sel Q) (hb : P.Bounded n) {S₁ S₂ : List (Config Q)}
    {c₁ c₂ : Config Q} (h₁ : StepSeqE (mixX P) (tieOfX (mixX P) T) P Config.init S₁ c₁)
    (h₂ : StepSeqE (mixX P) (tieOfX (mixX P) T) P Config.init S₂ c₂) (hG : c₁.G = c₂.G) :
    S₁ = S₂ ∧ c₁ = c₂ :=
  optimalityE (tieQ9E_tieOfX _ T) hb h₁ h₂ hG

/-- **Termination** with exclusive accesses. -/
theorem mixX_wf (T : Sel Q) (hb : P.Bounded n) :
    WellFounded (fun b a : {c : Config Q // ReachE (mixX P) (tieOfX (mixX P) T) P c} =>
      StepE (mixX P) (tieOfX (mixX P) T) P a.1 b.1) :=
  stepE_wf (tieQ9E_tieOfX _ T) hb

/-- **The exit** with exclusive accesses: a reached configuration that is full or has a step
reaches a full one. -/
theorem mixX_reaches_full (T : Sel Q) (hb : P.Bounded n) {c : Config Q}
    (hc : ReachE (mixX P) (tieOfX (mixX P) T) P c)
    (h : (mixX P).FullM P.toProgram c.G ∨ ∃ c₁, StepE (mixX P) (tieOfX (mixX P) T) P c c₁) :
    ∃ c', ReflTransGen (StepE (mixX P) (tieOfX (mixX P) T) P) c c' ∧
      (mixX P).FullM P.toProgram c'.G :=
  reaches_fullE hb (mixX_extensible P) (mixX_exclExtensible P) hc h

/-- A fruitless reached configuration is blocked. -/
theorem mixX_blocked_of_fruitless (T : Sel Q) (hb : P.Bounded n) {c : Config Q}
    (hc : ReachE (mixX P) (tieOfX (mixX P) T) P c)
    (hfr : ¬ ∃ c', ReflTransGen (StepE (mixX P) (tieOfX (mixX P) T) P) c c' ∧
      (mixX P).FullM P.toProgram c'.G) :
    ¬ ∃ c₁, StepE (mixX P) (tieOfX (mixX P) T) P c c₁ :=
  blocked_of_fruitlessE hb (mixX_extensible P) (mixX_exclExtensible P) hc hfr

theorem consMixXB_iff (P : XProg Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) :
    consMixXB P G = true ↔ (mixX P).cons G := by
  unfold consMixXB
  rw [Bool.and_eq_true, Graph.consMixB_iff hS hC, decide_eq_true_iff, atomicC_iff]
  exact Iff.rfl

theorem usableMixXB_iff (P : XProg Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) (e : Ev Q) :
    usableGB (consMixXB P) G e = true ↔ (mixX P).Usable G e := by
  unfold usableGB ModelX.Usable
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (consMixXB_iff P (hS.add _ _ _ _) (hC.add _ _ _ _)).mp h⟩
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (consMixXB_iff P (hS.add _ _ _ _) (hC.add _ _ _ _)).mpr h⟩

/-- `nextMixEC` is the scheduler with the mate rule of `mixX P`. -/
theorem nextMixEC_eq (P : XProg Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) :
    nextMixEC P G = (mixX P).nextE P G := by
  unfold nextMixEC nextGEC nextGC ModelX.nextE ModelX.nextP ModelX.availM
  rw [matesC_eq]
  congr 2
  apply List.filterMap_congr
  intro t _
  congr 1
  funext e
  rw [Bool.eq_iff_iff, usableMixXB_iff P hS hC, @decide_eq_true_iff _ (Classical.propDecidable _)]

theorem tieMixXC_eq (T : Sel Q) (P : XProg Q) {X : Graph Q} (hS : X.Supp) (hC : X.CoLoc)
    (e : Ev Q) : tieMixXC T P X e = tieOfX (mixX P) T X e := by
  unfold tieMixXC tieOfX Sel.pick Graph.cands
  congr 3
  apply Finset.filter_congr
  intro s _
  rw [consMixXB_iff P (hS.add _ _ _ _) (hC.add _ _ _ _), consCX_iff]

theorem succMixEC_spec (T : Sel Q) (P : XProg Q) :
    SuccSpecR (StepE (mixX P) (tieOfX (mixX P) T) P) (fun c => (mixX P).nextE P c.G = none)
      (succMixEC T P) := by
  intro c hc
  have hI : c.InvE (mixX P) P.toProgram := ReachE.sound (show ReachE _ _ _ c from hc)
  have h := succB_spec_inv (N := mixX P) (tie := tieOfX (mixX P) T) (P := P.toProgram)
    schedSel_nextE (fun _ hS hC => consMixXB_iff P hS hC)
    (fun _ hS hC e => tieMixXC_eq T P hS hC e) (fun _ hS hC => nextMixEC_eq P hS hC) hI
  exact ⟨h.1, fun l hl => ⟨(h.2 l hl).1, fun d => ((h.2 l hl).2 d).trans stepE_iff_stepN.symm⟩⟩

/-- The specification of the executable explorer with exclusive accesses, for any fuel with which
the run does not report exhaustion. -/
theorem exploreMixEC_spec_of_not_exhausted (T : Sel Q) {P : XProg Q} {k : ℕ} (hb : P.Bounded k)
    {fuel : ℕ} (hex : (exploreMixEC T P fuel).exhausted = false) :
    ((exploreMixEC T P fuel).reported.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreMixEC T P fuel).reported ↔
        ReachE (mixX P) (tieOfX (mixX P) T) P c ∧ (mixX P).nextE P c.G = none) ∧
      (∀ G, G ∈ (exploreMixEC T P fuel).reported.map Config.G ↔ (mixX P).SemE P.toProgram G) ∧
      ((exploreMixEC T P fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreMixEC T P fuel).seen ↔ ReachE (mixX P) (tieOfX (mixX P) T) P c) := by
  have hT := tieQ9E_tieOfX (mixX P) T
  obtain ⟨hsn, hsm, hrn, hrm⟩ :=
    exploreR_spec_of_not_exhausted (succMixEC_spec T P) (searchR_E hT hb) hex
  have hinj : ∀ x, ReachE (mixX P) (tieOfX (mixX P) T) P x →
      ∀ y, ReachE (mixX P) (tieOfX (mixX P) T) P y → x.G = y.G → x = y :=
    fun x hx y hy h => ReachE.eq_of_abs_eq hT hb hx hy h
  refine ⟨hrn.map_on fun x hx y hy h => hinj x ((hrm x).mp hx).1 y ((hrm y).mp hy).1 h, hrm,
    fun G => ?_, hsn.map_on fun x hx y hy h => hinj x ((hsm x).mp hx) y ((hsm y).mp hy) h, hsm⟩
  constructor
  · intro hG
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hG
    exact reported_mem_semE ((hrm c).mp hc).1 ((hrm c).mp hc).2
  · intro hG
    obtain ⟨c, hc, hcG, hn⟩ := completeE hT hb (mixX_extensible P) hG
    exact List.mem_map.mpr ⟨c, (hrm c).mpr ⟨hc, hn⟩, hcG⟩

/-- **The specification of the executable explorer with exclusive accesses**: with a fuel of at
least the number of reachable configurations, the run does not report exhaustion, and the
conclusions of `exploreMixEC_spec_of_not_exhausted` hold. -/
theorem exploreMixEC_spec (T : Sel Q) {P : XProg Q} {k : ℕ} (hb : P.Bounded k) {fuel : ℕ}
    (hfuel : {c | ReachE (mixX P) (tieOfX (mixX P) T) P c}.ncard ≤ fuel) :
    (exploreMixEC T P fuel).exhausted = false ∧
      ((exploreMixEC T P fuel).reported.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreMixEC T P fuel).reported ↔
        ReachE (mixX P) (tieOfX (mixX P) T) P c ∧ (mixX P).nextE P c.G = none) ∧
      (∀ G, G ∈ (exploreMixEC T P fuel).reported.map Config.G ↔ (mixX P).SemE P.toProgram G) ∧
      ((exploreMixEC T P fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreMixEC T P fuel).seen ↔ ReachE (mixX P) (tieOfX (mixX P) T) P c) := by
  have hex : (exploreMixEC T P fuel).exhausted = false :=
    exploreR_not_exhausted (succMixEC_spec T P) (searchR_E (tieQ9E_tieOfX (mixX P) T) hb)
      (reachE_finite hb) hfuel
  exact ⟨hex, exploreMixEC_spec_of_not_exhausted T hb hex⟩

/-- A run without exhaustion that reports `N` configurations counts the semantics. -/
theorem semMixE_ncard_of_run (T : Sel Q) {P : XProg Q} {k : ℕ} (hb : P.Bounded k) {fuel N : ℕ}
    (h : (exploreMixEC T P fuel).exhausted = false ∧
      (exploreMixEC T P fuel).reported.length = N) :
    {G | (mixX P).SemE P.toProgram G}.ncard = N := by
  classical
  obtain ⟨hnd, -, hsem, -⟩ := exploreMixEC_spec_of_not_exhausted T hb h.1
  have hset : {G | (mixX P).SemE P.toProgram G} =
      (((exploreMixEC T P fuel).reported.map Config.G).toFinset : Set (Graph Q)) := by
    ext G
    simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset]
    exact (hsem G).symm
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map, h.2]

end Excl

end Mixed.Pf

#print axioms Mixed.Pf.Model.mix
#print axioms Mixed.Pf.Model.fifo
#print axioms Mixed.Pf.consMix_ofMust_iff
#print axioms Mixed.Pf.consMix_ofMust_iff_comb
#print axioms Mixed.Pf.reachX_mix_iff_sc
#print axioms Mixed.Pf.reachX_mix_iff_p2p
#print axioms Mixed.Pf.reachX_mix_iff_fifo
#print axioms Mixed.Pf.mix_complete
#print axioms Mixed.Pf.mix_optimality
#print axioms Mixed.Pf.mix_wf
#print axioms Mixed.Pf.Graph.consMixB_iff
#print axioms Mixed.Pf.exploreMixC_spec
#print axioms Mixed.Pf.semMix_ncard_of_run
#print axioms Mixed.Pf.mixX_extensible
#print axioms Mixed.Pf.mixX_exclExtensible
#print axioms Mixed.Pf.mixX_complete
#print axioms Mixed.Pf.mixX_optimality
#print axioms Mixed.Pf.mixX_wf
#print axioms Mixed.Pf.mixX_reaches_full
#print axioms Mixed.Pf.exploreMixEC_spec
#print axioms Mixed.Pf.semMixE_ncard_of_run
