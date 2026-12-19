import Mazurkiewicz.Mixed.Proof.MboxModel
import Mathlib.Order.Extension.Linear

/-!
# Mailbox messages: the searches and the explorers

* The search theorems for `Model.all` (soundness, completeness, uniqueness, termination) as
  instances of the generic theorems.
* The executable test: on a well-formed supported graph, `mboxL` over a list of the events
  decides `Mbox` (`mbox_iff_mboxL`: `hb ∪ Forced` is acyclic on the mailbox sends iff a strict
  total order containing it exists, by a linear extension); `mboxB`, `consAllB_iff`; the
  executable explorer `exploreAllC` and its specification.
* Exclusive accesses: `allX P` (`ConsAll` and atomicity), `allX_extensible`,
  `allX_exclExtensible` (the write is placed directly after the source of its read,
  `scX_place_src`), the search theorems with the mate rule, and `exploreAllEC` with its
  specification.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.unusedDecidableInType false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-! ### The search -/

section Search

variable {P : Program Q} {n : ℕ}

theorem all_tieOK (T : Sel Q) : TieQ9 Model.all (tieOf Model.all T) := tieQ9_tieOf _ T

/-- **Soundness**: a reachable configuration without next event is in the semantics. -/
theorem all_sound (T : Sel Q) {c : Config Q} (h : ReachX Model.all (tieOf Model.all T) P c)
    (hn : Model.all.nextP P c.G = none) : Model.all.Sem P c.G :=
  reported_mem_semX h hn

/-- **Completeness**: for a bounded program, every graph of the semantics is the graph of a
reachable configuration without next event. -/
theorem all_complete (T : Sel Q) (hb : P.Bounded n) {G : Graph Q} (hG : Model.all.Sem P G) :
    ∃ c, ReachX Model.all (tieOf Model.all T) P c ∧ c.G = G ∧ Model.all.nextP P c.G = none :=
  completeX (all_tieOK T) hb hG

theorem all_reported_iff_sem (T : Sel Q) (hb : P.Bounded n) {G : Graph Q} :
    (∃ c, ReachX Model.all (tieOf Model.all T) P c ∧ Model.all.nextP P c.G = none ∧ c.G = G) ↔
      Model.all.Sem P G :=
  reported_iff_semX (all_tieOK T) hb

/-- **Uniqueness**: two step sequences from the initial configuration ending in the same graph
are equal. -/
theorem all_optimality (T : Sel Q) (hb : P.Bounded n) {S₁ S₂ : List (Config Q)}
    {c₁ c₂ : Config Q} (h₁ : StepSeq Model.all (tieOf Model.all T) P Config.init S₁ c₁)
    (h₂ : StepSeq Model.all (tieOf Model.all T) P Config.init S₂ c₂) (hG : c₁.G = c₂.G) :
    S₁ = S₂ ∧ c₁ = c₂ :=
  optimalityX (all_tieOK T) hb h₁ h₂ hG

theorem all_eq_of_abs_eq (T : Sel Q) (hb : P.Bounded n) {c₁ c₂ : Config Q}
    (h₁ : ReachX Model.all (tieOf Model.all T) P c₁)
    (h₂ : ReachX Model.all (tieOf Model.all T) P c₂) (hG : c₁.G = c₂.G) : c₁ = c₂ :=
  ReachX.eq_of_abs_eq (all_tieOK T) hb h₁ h₂ hG

/-- **Termination**: finitely many reachable configurations, and no infinite step sequence. -/
theorem all_reach_finite (T : Sel Q) (hb : P.Bounded n) :
    {c : Config Q | ReachX Model.all (tieOf Model.all T) P c}.Finite :=
  reachX_finite (all_tieOK T) hb

theorem all_wf (T : Sel Q) (hb : P.Bounded n) :
    WellFounded (fun b a : {c : Config Q // ReachX Model.all (tieOf Model.all T) P c} =>
      StepX Model.all (tieOf Model.all T) P a.1 b.1) :=
  stepX_wf (all_tieOK T) hb

end Search

/-! ### The executable test -/

variable [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

namespace Graph

/-- The relation of the test: `hb` or `Forced`, into a mailbox send. -/
def MboxK (G : Graph Q) (a b : Ev Q) : Prop := G.MboxSend b ∧ (G.hb a b ∨ G.Forced a b)

variable {G : Graph Q}

/-- An order of the mailbox condition contains the forced edges. -/
theorem MboxOrd.of_forced {L : Ev Q → Ev Q → Prop} (hG : G.Wf) (hL : G.MboxOrd L)
    (hB : G.CondB (soMbox L)) (hC : G.CondC (soMbox L)) {a b : Ev Q} (h : G.Forced a b) :
    L a b := by
  obtain ⟨ha, hb, hbG, hne, hd, r, hr, hra, hv, hnq⟩ := h
  have haG := hG.rf_mem r a hra
  rcases hL.total a b ⟨haG, ha⟩ ⟨hbG, hb⟩ (Ne.symm hne) with h | h
  · exact h
  · exfalso
    by_cases hU : ∃ q ∈ G.events, G.rf q = some (.snd b)
    · obtain ⟨q, hq, hqb⟩ := hU
      have ht : q.tid = r.tid := by
        have h1 := (hG.rf_match q b hqb).dst
        have h2 := (hG.rf_match r a hra).dst
        rw [hd, h2] at h1
        exact (Option.some.inj h1).symm
      have hqr : q ≠ r := fun h' => by
        subst h'
        rw [hra] at hqb
        exact hne (Src.snd.inj (Option.some.inj hqb)).symm
      have hidx : q.idx ≠ r.idx := fun h' => hqr (hG.idx_inj q hq r hr ht h')
      rcases Nat.lt_or_gt_of_ne hidx with hlt | hlt
      · exact hnq ⟨q, hq, hqb, ⟨hq, hr, ht, hlt⟩⟩
      · exact hC r hr q hq b hbG a haG ⟨⟨hr, hq, ht.symm, hlt⟩, hqb, ⟨hb, ha, h⟩, hd, hra, hv⟩
    · push Not at hU
      exact hB b ((mem_US _).mpr ⟨hbG, hb.isSend, hU⟩) a haG r hr ⟨⟨hb, ha, h⟩, hd, hra, hv⟩

/-- **The mailbox condition is an acyclicity condition**: on a well-formed graph, some strict
total order on the mailbox sends contains `hb` and satisfies (b), (c) iff `hb ∪ Forced` (into
mailbox sends) is acyclic. From right to left: a linear extension. -/
theorem mbox_iff_acyclic (hG : G.Wf) : G.Mbox ↔ Maz.Acyclic G.MboxK := by
  constructor
  · rintro ⟨L, hL, hB, hC⟩
    have hstep : ∀ a b, G.MboxSend a → G.MboxK a b → L a b := by
      rintro a b ha ⟨hb, h | h⟩
      · exact hL.hb a b ha hb h
      · exact hL.of_forced hG hB hC h
    have htgt : ∀ a b, TransGen G.MboxK a b → G.MboxSend b := by
      intro a b h
      induction h with
      | single h => exact h.1
      | tail _ h _ => exact h.1
    have hpath : ∀ a b, G.MboxSend a → TransGen G.MboxK a b → L a b := by
      intro a b ha h
      induction h with
      | single h => exact hstep _ _ ha h
      | @tail c d hac hcd ih =>
        exact hL.trans a c d ha (htgt _ _ hac) hcd.1 ih (hstep c d (htgt _ _ hac) hcd)
    intro a h
    exact hL.irrefl a (htgt a a h) (hpath a a (htgt a a h) h)
  · intro hac
    let r := ReflTransGen G.MboxK
    have hpo : IsPartialOrder (Ev Q) r :=
      { refl := fun _ => ReflTransGen.refl
        trans := fun _ _ _ h1 h2 => h1.trans h2
        antisymm := fun a b h1 h2 => by
          rcases reflTransGen_iff_eq_or_transGen.mp h1 with h | h
          · exact h.symm
          · exact absurd (h.trans_right h2) (hac b) }
    obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
    have hsym : ∀ a b, s a b → s b a → a = b := fun a b h1 h2 => hs.antisymm a b h1 h2
    have hK : ∀ a b, G.MboxK a b → s a b := fun a b h => hrs _ _ (ReflTransGen.single h)
    let L : Ev Q → Ev Q → Prop := fun a b => s a b ∧ a ≠ b
    have hnot : ∀ a b, G.MboxK a b → ¬ L b a := fun a b h hba => hba.2 (hsym _ _ hba.1 (hK a b h))
    refine ⟨L, ⟨fun a _ h => h.2 rfl, fun a b c _ _ _ h1 h2 => ⟨hs.trans _ _ _ h1.1 h2.1, ?_⟩,
      fun a b _ _ hne => ?_, fun a b _ hb h => ⟨hK a b ⟨hb, Or.inl h⟩, ?_⟩⟩, ?_, ?_⟩
    · rintro rfl
      exact h1.2 (hsym _ _ h1.1 h2.1)
    · rcases hs.total a b with h | h
      · exact Or.inl ⟨h, hne⟩
      · exact Or.inr ⟨h, fun h' => hne h'.symm⟩
    · rintro rfl
      exact hac a (TransGen.single ⟨hb, Or.inl h⟩)
    · intro s' hs' s₀ _ r₀ hr₀ ⟨⟨h1, h2, hL'⟩, hd, hrs₀, hv⟩
      obtain ⟨hs'G, -, hu⟩ := (mem_US _).mp hs'
      exact hnot s₀ s' ⟨⟨hs'G, h1⟩, Or.inr ⟨h2, h1, hs'G, hL'.2, hd, r₀, hr₀, hrs₀, hv,
        fun ⟨q, hq, hqs, _⟩ => hu q hq hqs⟩⟩ hL'
    · intro r₀ hr₀ q _ s' hs' s₀ _ ⟨hpo, hqs, ⟨h1, h2, hL'⟩, hd, hrs₀, hv⟩
      refine hnot s₀ s' ⟨⟨hs', h1⟩, Or.inr ⟨h2, h1, hs', hL'.2, hd, r₀, hr₀, hrs₀, hv, ?_⟩⟩ hL'
      rintro ⟨q', _, hq's, hpo'⟩
      have := hG.rf_once q q' s' hqs hq's
      subst this
      exact absurd (hpo.2.2.2.trans hpo'.2.2.2) (lt_irrefl _)

theorem hbL_iff (hG : G.Wf) (hS : G.Supp) {L : List (Ev Q)} (hm : ∀ e, e ∈ G.events ↔ e ∈ L)
    (a b : Ev Q) : G.hbL L a b = true ↔ G.hb a b := by
  have hP : G.Pres L (wLocs L) := by
    refine ⟨hm, fun e he => hS.1 e (fun h => he ((hm e).mp h)), fun x hx => ?_⟩
    rcases hco : G.co x with _ | ⟨y, l⟩
    · rfl
    · exfalso
      have hy : y ∈ G.co x := by rw [hco]; exact List.mem_cons_self
      exact hx (mem_wLocs.mpr ⟨y, (hm y).mp (hS.2 x y hy), hG.coLoc x y hy⟩)
  have hR : (fun x y => decide (G.HbFin (wLocs L) x y) = true) = G.hbStep := by
    funext x y
    exact propext (decide_eq_true_iff.trans (hbFin_iff hP x y))
  unfold hbL
  rw [Condpor.Targets.reachNF_eq, Maz.reachN_iff _ _ (fun x y h => by
    have h' : G.hbStep x y := (hbFin_iff hP x y).mp (of_decide_eq_true h)
    refine (hm y).mp ?_
    rcases h' with h' | ⟨z, h'⟩ | ⟨z, -, -, hy, -⟩
    · exact porfStep_target h'
    · exact hG.co_sub h'.2.1
    · exact hG.co_sub hy), hR]
  rfl

/-- The test over a list of the events decides the mailbox condition on well-formed supported
graphs. -/
theorem mbox_iff_mboxL (hG : G.Wf) (hS : G.Supp) {L : List (Ev Q)}
    (hm : ∀ e, e ∈ G.events ↔ e ∈ L) : G.mboxL L = true ↔ G.Mbox := by
  rw [mbox_iff_acyclic hG]
  simp only [mboxL]
  rw [Condpor.Targets.acyclicBF_eq, Maz.acyclicB_iff _ _ (fun a b h => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1)]
  have hR : (fun a b => (decide (b ∈ L.filter fun a => decide (a.SendOf .mbox)) &&
      (G.hbL L a b || decide (G.Forced a b))) = true) = G.MboxK := by
    funext a b
    apply propext
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.mem_filter,
      hbL_iff hG hS hm, MboxK, MboxSend, hm]
  rw [hR]

theorem hbL_perm (G : Graph Q) {L L' : List (Ev Q)} (hp : L.Perm L') (a b : Ev Q) :
    G.hbL L a b = G.hbL L' a b := by
  have hw : (fun x y => decide (G.HbFin (wLocs L) x y)) =
      (fun x y => decide (G.HbFin (wLocs L') x y)) := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    unfold HbFin
    simp only [mem_wLocs, hp.mem_iff]
  unfold hbL
  rw [hw, Condpor.Targets.reachNF_eq, Condpor.Targets.reachNF_eq, hp.length_eq, reachN_perm _ hp]

theorem mboxL_perm (G : Graph Q) {L L' : List (Ev Q)} (hp : L.Perm L') :
    G.mboxL L = G.mboxL L' := by
  simp only [mboxL]
  have hS := hp.filter (fun a => decide (a.SendOf .mbox))
  rw [acyclicBF_perm _ hS]
  congr 1
  funext a b
  rw [hbL_perm G hp a b]
  simp only [hS.mem_iff]

/-- The executable mailbox test. -/
def mboxB (G : Graph Q) : Bool :=
  Quotient.liftOn G.events.val (fun L => G.mboxL L) (fun _ _ hp => G.mboxL_perm hp)

theorem mboxB_iff (hG : G.Wf) (hS : G.Supp) : G.mboxB = true ↔ G.Mbox := by
  obtain ⟨L, hL⟩ := Quotient.exists_rep G.events.val
  have hL' : (L : Multiset (Ev Q)) = G.events.val := hL
  have hm : ∀ e, e ∈ G.events ↔ e ∈ L := fun e => by
    rw [← Finset.mem_val, ← hL', Multiset.mem_coe]
  have : G.mboxB = G.mboxL L := by
    unfold mboxB
    rw [← hL']
    rfl
  rw [this, mbox_iff_mboxL hG hS hm]

theorem mbox_of_none (h : ∀ a ∈ G.events, ¬ a.SendOf .mbox) : G.Mbox :=
  ⟨fun _ _ => False,
    ⟨fun a ha => absurd ha.2 (h a ha.1), fun a _ _ ha => absurd ha.2 (h a ha.1),
      fun a _ ha => absurd ha.2 (h a ha.1), fun a _ ha => absurd ha.2 (h a ha.1)⟩,
    fun _ _ _ _ _ _ hx => hx.1.2.2, fun _ _ _ _ _ _ _ _ hx => hx.2.2.1.2.2⟩

/-- The executable test of `ConsAll` (the mailbox condition tested only if the graph has a
mailbox send). -/
def consAllB (G : Graph Q) : Bool :=
  G.consMixB && (!decide (∃ a ∈ G.events, a.SendOf .mbox) || G.mboxB)

/-- The executable test decides `ConsAll` on supported, `co`-located graphs. -/
theorem consAllB_iff (hS : G.Supp) (hC : G.CoLoc) : G.consAllB = true ↔ G.ConsAll := by
  unfold consAllB
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    consMixB_iff hS hC]
  constructor
  · rintro ⟨hm, h | h⟩
    · exact ⟨hm.1, hm.2.1, hm.2.2, mbox_of_none (fun a ha h' => h ⟨a, ha, h'⟩)⟩
    · exact ⟨hm.1, hm.2.1, hm.2.2, (mboxB_iff hm.1.1 hS).mp h⟩
  · intro hc
    exact ⟨hc.mix, Or.inr ((mboxB_iff hc.wf hS).mpr hc.2.2.2)⟩

end Graph

/-- The executable test of `consAllX P`. -/
def consAllXB (P : XProg Q) (G : Graph Q) : Bool := G.consAllB && decide (AtomicC P G)

/-- The executable tie of a selection with all four models. -/
def tieAllC (T : Sel Q) : Tie Q := T.pick (fun G => G.consAllB)

/-- The scheduler with all four models. -/
def nextAllC (P : Program Q) (G : Graph Q) : Option (Ev Q) := nextGC (fun G => G.consAllB) P G

/-- The executable successor function with all four models. -/
def succAllC (T : Sel Q) (P : Program Q) (c : Config Q) : Option (List (Config Q)) :=
  succB (fun G => G.consAllB) (tieAllC T) (nextAllC P) c

/-- The executable explorer with all four models. -/
def exploreAllC (T : Sel Q) (P : Program Q) (fuel : ℕ) : ResultX Q := exploreX (succAllC T P) fuel

/-- The executable tie with all four models and atomicity. -/
def tieAllXC (T : Sel Q) (P : XProg Q) : Tie Q := T.pick (consAllXB P)

/-- The scheduler with the mate rule, with all four models and atomicity. -/
def nextAllEC (P : XProg Q) (G : Graph Q) : Option (Ev Q) := nextGEC (consAllXB P) P G

/-- The executable successor function of the search with exclusive accesses, all four models. -/
def succAllEC (T : Sel Q) (P : XProg Q) (c : Config Q) : Option (List (Config Q)) :=
  succB (consAllXB P) (tieAllXC T P) (nextAllEC P) c

/-- The executable explorer of the search with exclusive accesses, all four models. -/
def exploreAllEC (T : Sel Q) (P : XProg Q) (fuel : ℕ) : ResultX Q :=
  exploreX (succAllEC T P) fuel


/-! ### The executable explorer -/

section Exec

theorem tieAllC_eq (T : Sel Q) {X : Graph Q} (hS : X.Supp) (hC : X.CoLoc) (e : Ev Q) :
    tieAllC T X e = tieOf Model.all T X e := by
  unfold tieAllC tieOf Sel.pick Graph.cands
  congr 3
  apply Finset.filter_congr
  intro s _
  rw [Graph.consAllB_iff (hS.add _ _ _ _) (hC.add _ _ _ _), consC_iff]
  exact Iff.rfl

theorem usableAllB_iff {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) (e : Ev Q) :
    usableGB (fun G => G.consAllB) G e = true ↔ Model.all.Usable G e := by
  unfold usableGB Model.Usable
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (Graph.consAllB_iff (hS.add _ _ _ _) (hC.add _ _ _ _)).mp h⟩
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (Graph.consAllB_iff (hS.add _ _ _ _) (hC.add _ _ _ _)).mpr h⟩

theorem nextAllC_eq (P : Program Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) :
    nextAllC P G = Model.all.nextP P G := by
  unfold nextAllC nextGC Model.nextP Model.availM
  congr 1
  apply List.filterMap_congr
  intro t _
  congr 1
  funext e
  rw [Bool.eq_iff_iff, usableAllB_iff hS hC, @decide_eq_true_iff _ (Classical.propDecidable _)]

/-- The executable successor function is duplicate-free and is the `StepX`-successor set, on
reachable configurations. -/
theorem succAllC_spec (T : Sel Q) {P : Program Q} :
    SuccSpec Model.all (tieOf Model.all T) P (succAllC T P) := fun _ hc =>
  succB_spec_inv (N := (Model.all : Model Q).toModelX) (sch := Model.all.nextP P)
    (tie := tieOf Model.all T) (schedSel_nextP _ P)
    (fun _ hS hC => Graph.consAllB_iff hS hC) (fun _ hS hC e => tieAllC_eq T hS hC e)
    (fun _ hS hC => nextAllC_eq P hS hC) hc.sound

/-- **The specification of the executable explorer**: with a fuel of at least the number of
reachable configurations, the run completes, reports pairwise distinct graphs, exactly the
semantics, and visits every reachable configuration once. -/
theorem exploreAllC_spec (T : Sel Q) {P : Program Q} {k : ℕ} (hb : P.Bounded k) {fuel : ℕ}
    (hfuel : {c | ReachX Model.all (tieOf Model.all T) P c}.ncard ≤ fuel) :
    (exploreAllC T P fuel).exhausted = false ∧
      ((exploreAllC T P fuel).reported.map Config.G).Nodup ∧
      (∀ G, G ∈ (exploreAllC T P fuel).reported.map Config.G ↔ Model.all.Sem P G) ∧
      ((exploreAllC T P fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreAllC T P fuel).seen ↔ ReachX Model.all (tieOf Model.all T) P c) :=
  exploreX_spec (succAllC_spec T) (all_tieOK T) hb hfuel

theorem exploreAllC_sound (T : Sel Q) {P : Program Q} {fuel : ℕ} :
    (∀ x ∈ (exploreAllC T P fuel).seen, ReachX Model.all (tieOf Model.all T) P x) ∧
      ∀ x ∈ (exploreAllC T P fuel).reported, Model.all.Sem P x.G :=
  exploreX_sound (succAllC_spec T)

theorem exploreAllC_spec_of_not_exhausted (T : Sel Q) {P : Program Q} {k : ℕ}
    (hb : P.Bounded k) {fuel : ℕ} (hex : (exploreAllC T P fuel).exhausted = false) :
    ((exploreAllC T P fuel).reported.map Config.G).Nodup ∧
      (∀ G, G ∈ (exploreAllC T P fuel).reported.map Config.G ↔ Model.all.Sem P G) ∧
      ((exploreAllC T P fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreAllC T P fuel).seen ↔ ReachX Model.all (tieOf Model.all T) P c) ∧
      (∀ c, c ∈ (exploreAllC T P fuel).reported ↔
        ReachX Model.all (tieOf Model.all T) P c ∧ Model.all.nextP P c.G = none) :=
  exploreX_spec_of_not_exhausted (succAllC_spec T) (all_tieOK T) hb hex

/-- The number of graphs of the semantics is the number of reports of a run that is not
exhausted. -/
theorem semAll_ncard_of_run (T : Sel Q) {P : Program Q} {k : ℕ} (hb : P.Bounded k) {fuel N : ℕ}
    (h : (exploreAllC T P fuel).exhausted = false ∧ (exploreAllC T P fuel).reported.length = N) :
    {G | Model.all.Sem P G}.ncard = N := by
  classical
  obtain ⟨hnd, hsem, -⟩ := exploreAllC_spec_of_not_exhausted T hb h.1
  have hset : {G | Model.all.Sem P G} =
      (((exploreAllC T P fuel).reported.map Config.G).toFinset : Set (Graph Q)) := by
    ext G
    simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset]
    exact (hsem G).symm
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map, h.2]

end Exec

/-! ### Exclusive accesses -/

section Excl

/-- The placement of `scX_place`, stated for the source of the read: a write placed directly
after the source of its read gives an SC graph with atomicity. -/
theorem scX_place_src (P : XProg Q) {G : Graph Q} {r e : Ev Q} {x : Loc} {s : MSrc Q} (hG : G.Wf)
    (hE : P.Exec G) (hc : (scX P).cons G) (hm : P.Mate G r e) (hx : e.IsWriteOf x)
    (hrs : G.mrf r = some s)
    (hfree : ¬ ∃ r' w', P.RMW G r' w' ∧ G.mrf r' = some s ∧ w'.IsWriteOf x ∧ G.ImmCo x s w') :
    ValidPos G x s ∧ (scX P).cons (G.addAt e s) := by
  have hn := hm.2.2.2.2.1
  have hidx := P.idx_of_nextEv hn
  have he : e ∉ G.events := hG.not_mem_of_idx_eq_cnt hidx
  have hr : r ∈ G.events := hm.1
  have hrx : r.IsReadOf x := hm.readOf hE hx
  have hret : e.tid = r.tid := nextEv_tid hn
  have hrei : e.idx = r.idx + 1 := hm.2.2.2.2.2.1
  have hcoe : ∀ y, e ∉ G.co y := fun y h => he (hG.co_sub h)
  have hv : ValidPos G x s := by
    cases s with
    | init => trivial
    | w p =>
      obtain ⟨hp, y, hry, hpy⟩ := hG.mrf_mem _ _ hrs
      rw [hrx.loc_eq hry]
      exact (hG.co_mem y p).mpr ⟨hp, hpy⟩
  have hpx : ∀ p, s = .w p → p ∈ G.co x := fun p h => by rw [h] at hv; exact hv
  have hco' : ∀ y, (G.addAt e s).co y =
      @ite _ (e.IsWriteOf y) (Ev.instDecidablePredIsWriteOf y e) (placeAfter (G.co y) e s) (G.co y) :=
    fun _ => rfl
  have hcox : (G.addAt e s).co x = placeAfter (G.co x) e s := by rw [hco', if_pos hx]
  have hcoy : ∀ y, e ∈ (G.addAt e s).co y → y = x := fun y h => by
    rw [hco'] at h
    split_ifs at h with hy
    · exact (hx.loc_eq hy).symm
    · exact absurd h (hcoe y)
  have hbef : ∀ y a b, a ≠ e → b ≠ e → (((G.addAt e s).co y).Before a b ↔ (G.co y).Before a b) := by
    intro y a b ha hb
    rw [hco']
    split_ifs
    · cases s with
      | init =>
        change (e :: G.co y).Before a b ↔ _
        rw [List.before_cons_iff]
        simp [Ne.symm ha, Ne.symm hb]
      | w p => exact List.before_insertAfter_old ha hb
    · exact Iff.rfl
  have hmemco : ∀ y z, z ≠ e → (z ∈ (G.addAt e s).co y ↔ z ∈ G.co y) := fun y z hz => by
    rw [hco']
    split_ifs
    · cases s <;> simp [placeAfter, hz]
    · exact Iff.rfl
  have hev : ∀ z, z ≠ e → (z ∈ (G.addAt e s).events ↔ z ∈ G.events) := fun z hz => by
    change z ∈ insert e G.events ↔ _
    simp [hz]
  have hrf : ∀ z, z ≠ e → (G.addAt e s).rf z = G.rf z := fun z hz => by
    change Function.update G.rf e none z = _
    rw [Function.update_of_ne hz]
  have hmrf : ∀ z, z ≠ e → (G.addAt e s).mrf z = G.mrf z := fun z hz => by
    change Function.update G.mrf e none z = _
    rw [Function.update_of_ne hz]
  have hrfe : (G.addAt e s).rf e = none := by change Function.update G.rf e none e = _; simp
  have hmrfe : (G.addAt e s).mrf e = none := by change Function.update G.mrf e none e = _; simp
  have hwadd : (G.add e none none none).Wf := ((Model.sc : Model Q).ext_write G e x hc.1 hidx hx).1
  -- the edges out of the write lead to writes `co`-after `s`
  have hout : ∀ b, (G.addAt e s).hbStep e b → b ∈ G.co x ∧
      (s = .init ∨ ∃ p, s = .w p ∧ (G.co x).Before p b) := by
    intro b h
    rcases h with h | ⟨y, h⟩ | ⟨y, -, hey, -⟩
    · exact absurd (show (G.add e none none none).porfStep e b from h)
        (hG.not_porfStep_add_left hidx (fun _ h => by cases h) (fun _ h => by cases h) b)
    · have hy := hcoy y h.1
      rw [hy, hcox] at h
      cases s with
      | init =>
        have h' : (e :: G.co x).Before e b := h
        rw [List.before_cons_iff] at h'
        rcases h' with ⟨-, -, hb⟩ | ⟨h1, -⟩
        · exact ⟨hb, Or.inl rfl⟩
        · exact absurd rfl h1
      | w p =>
        have h' := (List.before_insertAfter_new_left (hpx p rfl) (hcoe x)).mp h
        exact ⟨h'.2.1, Or.inr ⟨p, rfl, h'⟩⟩
    · exact absurd hx.isWrite hey.not_isWrite
  -- each event with an edge into the write reaches every such write in `G`
  have hin : ∀ a b, a ≠ e → (G.addAt e s).hbStep a e → b ∈ G.co x →
      (s = .init ∨ ∃ p, s = .w p ∧ (G.co x).Before p b) → TransGen G.hbStep a b := by
    intro a b hae h hb hbs
    have hfr : G.frRel r b := by
      refine ⟨x, hr, hrx, hb, ?_⟩
      rcases hbs with rfl | ⟨p, rfl, hpb⟩
      · exact Or.inl hrs
      · exact Or.inr ⟨p, hrs, hpb⟩
    rcases h with (hpo | ⟨-, h⟩ | ⟨-, h⟩) | ⟨y, h⟩ | ⟨y, ha, hay, hey, hsrc⟩
    · obtain ⟨ha, -, ht, hi⟩ := hpo
      have haG := (hev a hae).mp ha
      by_cases har : a = r
      · rw [har]; exact TransGen.single (Or.inr (Or.inr hfr))
      · have hlt : a.idx < r.idx := by
          rcases Nat.lt_or_ge a.idx r.idx with h | h
          · exact h
          · exact absurd (hG.idx_inj a haG r hr (ht.trans hret) (by omega)) har
        exact TransGen.head (Or.inl (Or.inl ⟨haG, hr, ht.trans hret, hlt⟩))
          (TransGen.single (Or.inr (Or.inr hfr)))
    · rw [hrfe] at h; cases h
    · rw [hmrfe] at h; cases h
    · have hy := hcoy y h.2.1
      rw [hy, hcox] at h
      cases s with
      | init =>
        have h' : (e :: G.co x).Before a e := h
        rw [List.before_cons_iff] at h'
        rcases h' with ⟨h1, -⟩ | ⟨-, h2, -⟩
        · exact absurd h1.symm hae
        · exact absurd rfl h2
      | w p =>
        rcases hbs with h0 | ⟨p', hp', hpb⟩
        · cases h0
        · rw [← MSrc.w.inj hp'] at hpb
          rcases (List.before_insertAfter_new_right (hpx p rfl) (hcoe x)).mp h with rfl | hap
          · exact TransGen.single (Or.inr (Or.inl ⟨x, hpb⟩))
          · exact TransGen.single (Or.inr (Or.inl ⟨x, hap.trans hpb⟩))
    · have hy := hcoy y hey
      rw [hy] at hay hsrc
      have haG := (hev a hae).mp ha
      rw [hmrf a hae] at hsrc
      rcases hsrc with h0 | ⟨w₀, hw₀, hbw⟩
      · exact TransGen.single (Or.inr (Or.inr ⟨x, haG, hay, hb, Or.inl h0⟩))
      · have hw₀e : w₀ ≠ e := fun h' => he (h' ▸ (hG.mrf_mem _ _ hw₀).1)
        rw [hcox] at hbw
        cases s with
        | init =>
          have h' : (e :: G.co x).Before w₀ e := hbw
          rw [List.before_cons_iff] at h'
          rcases h' with ⟨h1, -⟩ | ⟨-, h2, -⟩
          · exact absurd h1.symm hw₀e
          · exact absurd rfl h2
        | w p =>
          rcases hbs with h0 | ⟨p', hp', hpb⟩
          · cases h0
          · rw [← MSrc.w.inj hp'] at hpb
            have hwb : (G.co x).Before w₀ b := by
              rcases (List.before_insertAfter_new_right (hpx p rfl) (hcoe x)).mp hbw with
                rfl | hwp
              · exact hpb
              · exact hwp.trans hpb
            exact TransGen.single (Or.inr (Or.inr ⟨x, haG, hay, hb, Or.inr ⟨w₀, hw₀, hwb⟩⟩))
  have hacyc : Maz.Acyclic (G.addAt e s).hbStep := by
    refine Maz.Acyclic.of_insert (r := G.hbStep) (e := e) hc.1.2 (fun a b h hae hbe => ?_) ?_ ?_
    · rcases h with h | ⟨y, h⟩ | ⟨y, ha, hay, hb, hsrc⟩
      · exact Or.inl ((hG.porfStep_add_cases hidx
          (show (G.add e none none none).porfStep a b from h)).resolve_right hbe)
      · exact Or.inr (Or.inl ⟨y, (hbef y a b hae hbe).mp h⟩)
      · refine Or.inr (Or.inr ⟨y, (hev a hae).mp ha, hay, (hmemco y b hbe).mp hb, ?_⟩)
        rw [hmrf a hae] at hsrc
        rcases hsrc with h0 | ⟨w₀, hw₀, hwb⟩
        · exact Or.inl h0
        · have hw₀e : w₀ ≠ e := fun h' => he (h' ▸ (hG.mrf_mem _ _ hw₀).1)
          exact Or.inr ⟨w₀, hw₀, (hbef y w₀ b hw₀e hbe).mp hwb⟩
    · intro h
      obtain ⟨hb, -⟩ := hout e h
      exact hcoe x hb
    · intro a b hae hbe ha hb hba
      obtain ⟨hbx, hbs⟩ := hout b hb
      exact hc.1.2 a (TransGen.trans_left (hin a b hae ha hbx hbs) hba)
  refine ⟨hv, ⟨hG.addAt_of_add he s hwadd, hacyc⟩, ?_⟩
  -- atomicity
  have hA := addLike_graph_addAt hG hidx s
  intro q m hqm s' hs' y hy
  by_cases hme : m = e
  · rw [hme] at hqm hy ⊢
    have hq : q ∈ G.events :=
      (Finset.mem_insert.mp hqm.1).resolve_left fun h => hqm.2.2.2.2.1.not_isWrite (h ▸ hx.isWrite)
    have hqr : q = r := hG.idx_inj q hq r hr (hqm.2.2.1.symm.trans hret) (by
      have := hqm.2.2.2.1
      omega)
    have hre : r ≠ e := fun h => he (h ▸ hr)
    rw [hqr, hmrf r hre, hrs] at hs'
    rw [← Option.some.inj hs', ← hx.loc_eq hy]
    exact Graph.ImmCo.placeAfter_self hpx hcox
  · have hold : P.RMW G q m := hA.rmw_old hG hqm hme
    have hqe : q ≠ e := fun h => he (h ▸ hold.1)
    have hs'G : G.mrf q = some s' := (hmrf q hqe).symm.trans hs'
    have hI := hc.2 q m hold s' hs'G y hy
    by_cases hey : e.IsWriteOf y
    · have hyx : x = y := hx.loc_eq hey
      subst hyx
      have hne : s' ≠ s := fun h => hfree ⟨q, m, hold, h ▸ hs'G, hy, h ▸ hI⟩
      exact hI.of_co_placeAfter hne (by rw [hco', if_pos hey])
    · exact hI.of_co_eq (by rw [hco', if_neg hey])

/-- **SC with all four models and atomicity**, as a `ModelX`. -/
noncomputable def allX (P : XProg Q) : ModelX Q where
  cons := consAllX P
  wf := fun _ h => h.1.1.1
  empty := ⟨(Model.all : Model Q).empty, ((scX P).empty).2⟩
  prefixClosed := fun G E hG hE =>
    ⟨(Model.all : Model Q).prefixClosed G E hG.1 hE, atomic_restrict hG.2 hE⟩
  ext_send := fun G e hG hidx hS =>
    ⟨(Model.all : Model Q).ext_send G e hG.1 hidx hS,
      ((scX P).ext_send G e ⟨hG.1.1, hG.2⟩ hidx hS).2⟩
  ext_loc := fun G e hG hidx hL =>
    ⟨(Model.all : Model Q).ext_loc G e hG.1 hidx hL,
      ((scX P).ext_loc G e ⟨hG.1.1, hG.2⟩ hidx hL).2⟩
  ext_nd := fun G e v hG hidx hN hv =>
    ⟨(Model.all : Model Q).ext_nd G e v hG.1 hidx hN hv,
      ((scX P).ext_nd G e v ⟨hG.1.1, hG.2⟩ hidx hN hv).2⟩
  ext_bot := fun G e hG hidx hNB =>
    ⟨(Model.all : Model Q).ext_bot G e hG.1 hidx hNB,
      ((scX P).ext_bot G e ⟨hG.1.1, hG.2⟩ hidx hNB).2⟩
  ext_recvB := fun G e hG hidx hB => by
    rcases (Model.all : Model Q).ext_recvB G e hG.1 hidx hB with ⟨s, hs, hc⟩ | h
    · exact Or.inl ⟨s, hs, hc, atomic_add hG.1.1.1 hG.2 hidx fun _ h =>
        h.2.2.2.2.2.1.not_isRecv hB.isRecv⟩
    · exact Or.inr h
  ext_read := fun G e x hG hidx hR =>
    ⟨(Model.all : Model Q).ext_read G e x hG.1 hidx hR,
      ((scX P).ext_read G e x ⟨hG.1.1, hG.2⟩ hidx hR).2⟩

/-- `allX` satisfies the write clauses. -/
theorem allX_extensible (P : XProg Q) : ExtensibleE P (allX P) where
  ext_write := fun G e x hG hE hc hn hx hex =>
    ⟨(Model.all : Model Q).ext_write G e x hc.1 (P.idx_of_nextEv hn) hx,
      ((scX_extensible P).ext_write G e x hG hE ⟨hc.1.1, hc.2⟩ hn hx hex).2⟩
  ext_wex := fun G r e x hG hE hc hm hx hmax =>
    ⟨(Model.all : Model Q).ext_write G e x hc.1 (P.idx_of_nextEv hm.2.2.2.2.1) hx,
      ((scX_extensible P).ext_wex G r e x hG hE ⟨hc.1.1, hc.2⟩ hm hx hmax).2⟩

/-- `allX` satisfies exclusive-write extensibility: the write is placed directly after the source
of its read (`scX_place_src`), which keeps the mailbox condition (`ConsAll.addAt_src`). -/
theorem allX_exclExtensible (P : XProg Q) : ExclExtensibleE P (allX P) := by
  intro G r e x s hG hE hc hm hx hrs hfree
  have hn := hm.2.2.2.2.1
  have hidx := P.idx_of_nextEv hn
  obtain ⟨hv, hsc⟩ := scX_place_src P hG hE ⟨hc.1.1, hc.2⟩ hm hx hrs
    (fun ⟨r', w', h1, h2, _, _⟩ => hfree ⟨r', w', h1, h2⟩)
  obtain ⟨-, hca⟩ := hc.1.addAt_src hidx hm.1 (hm.readOf hE hx) (nextEv_tid hn)
    hm.2.2.2.2.2.1 hx hrs
  exact ⟨s, hv, hca, hsc.2⟩

variable {P : XProg Q} {n : ℕ}

/-- **Soundness** with exclusive accesses. -/
theorem allX_sound (T : Sel Q) {c : Config Q} (h : ReachE (allX P) (tieOfX (allX P) T) P c)
    (hn : (allX P).nextE P c.G = none) : (allX P).SemE P.toProgram c.G :=
  reported_mem_semE h hn

/-- **Completeness** with exclusive accesses. -/
theorem allX_complete (T : Sel Q) (hb : P.Bounded n) {G : Graph Q}
    (hG : (allX P).SemE P.toProgram G) :
    ∃ c, ReachE (allX P) (tieOfX (allX P) T) P c ∧ c.G = G ∧ (allX P).nextE P c.G = none :=
  completeE (tieQ9E_tieOfX _ T) hb (allX_extensible P) hG

/-- **Uniqueness** with exclusive accesses. -/
theorem allX_optimality (T : Sel Q) (hb : P.Bounded n) {S₁ S₂ : List (Config Q)}
    {c₁ c₂ : Config Q} (h₁ : StepSeqE (allX P) (tieOfX (allX P) T) P Config.init S₁ c₁)
    (h₂ : StepSeqE (allX P) (tieOfX (allX P) T) P Config.init S₂ c₂) (hG : c₁.G = c₂.G) :
    S₁ = S₂ ∧ c₁ = c₂ :=
  optimalityE (tieQ9E_tieOfX _ T) hb h₁ h₂ hG

/-- **Termination** with exclusive accesses. -/
theorem allX_wf (T : Sel Q) (hb : P.Bounded n) :
    WellFounded (fun b a : {c : Config Q // ReachE (allX P) (tieOfX (allX P) T) P c} =>
      StepE (allX P) (tieOfX (allX P) T) P a.1 b.1) :=
  stepE_wf (tieQ9E_tieOfX _ T) hb

/-- **The exit** with exclusive accesses: a reached configuration that is full or has a step
reaches a full one. -/
theorem allX_reaches_full (T : Sel Q) (hb : P.Bounded n) {c : Config Q}
    (hc : ReachE (allX P) (tieOfX (allX P) T) P c)
    (h : (allX P).FullM P.toProgram c.G ∨ ∃ c₁, StepE (allX P) (tieOfX (allX P) T) P c c₁) :
    ∃ c', ReflTransGen (StepE (allX P) (tieOfX (allX P) T) P) c c' ∧
      (allX P).FullM P.toProgram c'.G :=
  reaches_fullE hb (allX_extensible P) (allX_exclExtensible P) hc h

/-- A fruitless reached configuration is blocked. -/
theorem allX_blocked_of_fruitless (T : Sel Q) (hb : P.Bounded n) {c : Config Q}
    (hc : ReachE (allX P) (tieOfX (allX P) T) P c)
    (hfr : ¬ ∃ c', ReflTransGen (StepE (allX P) (tieOfX (allX P) T) P) c c' ∧
      (allX P).FullM P.toProgram c'.G) :
    ¬ ∃ c₁, StepE (allX P) (tieOfX (allX P) T) P c c₁ :=
  blocked_of_fruitlessE hb (allX_extensible P) (allX_exclExtensible P) hc hfr

theorem consAllXB_iff (P : XProg Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) :
    consAllXB P G = true ↔ (allX P).cons G := by
  unfold consAllXB
  rw [Bool.and_eq_true, Graph.consAllB_iff hS hC, decide_eq_true_iff, atomicC_iff]
  exact Iff.rfl

theorem usableAllXB_iff (P : XProg Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) (e : Ev Q) :
    usableGB (consAllXB P) G e = true ↔ (allX P).Usable G e := by
  unfold usableGB ModelX.Usable
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (consAllXB_iff P (hS.add _ _ _ _) (hC.add _ _ _ _)).mp h⟩
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (consAllXB_iff P (hS.add _ _ _ _) (hC.add _ _ _ _)).mpr h⟩

/-- `nextAllEC` is the scheduler with the mate rule of `allX P`. -/
theorem nextAllEC_eq (P : XProg Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) :
    nextAllEC P G = (allX P).nextE P G := by
  unfold nextAllEC nextGEC nextGC ModelX.nextE ModelX.nextP ModelX.availM
  rw [matesC_eq]
  congr 2
  apply List.filterMap_congr
  intro t _
  congr 1
  funext e
  rw [Bool.eq_iff_iff, usableAllXB_iff P hS hC, @decide_eq_true_iff _ (Classical.propDecidable _)]

theorem tieAllXC_eq (T : Sel Q) (P : XProg Q) {X : Graph Q} (hS : X.Supp) (hC : X.CoLoc)
    (e : Ev Q) : tieAllXC T P X e = tieOfX (allX P) T X e := by
  unfold tieAllXC tieOfX Sel.pick Graph.cands
  congr 3
  apply Finset.filter_congr
  intro s _
  rw [consAllXB_iff P (hS.add _ _ _ _) (hC.add _ _ _ _), consCX_iff]

theorem succAllEC_spec (T : Sel Q) (P : XProg Q) :
    SuccSpecR (StepE (allX P) (tieOfX (allX P) T) P) (fun c => (allX P).nextE P c.G = none)
      (succAllEC T P) := by
  intro c hc
  have hI : c.InvE (allX P) P.toProgram := ReachE.sound (show ReachE _ _ _ c from hc)
  have h := succB_spec_inv (N := allX P) (tie := tieOfX (allX P) T) (P := P.toProgram)
    schedSel_nextE (fun _ hS hC => consAllXB_iff P hS hC)
    (fun _ hS hC e => tieAllXC_eq T P hS hC e) (fun _ hS hC => nextAllEC_eq P hS hC) hI
  exact ⟨h.1, fun l hl => ⟨(h.2 l hl).1, fun d => ((h.2 l hl).2 d).trans stepE_iff_stepN.symm⟩⟩

/-- The specification of the executable explorer with exclusive accesses, for any fuel with which
the run does not report exhaustion. -/
theorem exploreAllEC_spec_of_not_exhausted (T : Sel Q) {P : XProg Q} {k : ℕ} (hb : P.Bounded k)
    {fuel : ℕ} (hex : (exploreAllEC T P fuel).exhausted = false) :
    ((exploreAllEC T P fuel).reported.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreAllEC T P fuel).reported ↔
        ReachE (allX P) (tieOfX (allX P) T) P c ∧ (allX P).nextE P c.G = none) ∧
      (∀ G, G ∈ (exploreAllEC T P fuel).reported.map Config.G ↔ (allX P).SemE P.toProgram G) ∧
      ((exploreAllEC T P fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreAllEC T P fuel).seen ↔ ReachE (allX P) (tieOfX (allX P) T) P c) := by
  have hT := tieQ9E_tieOfX (allX P) T
  obtain ⟨hsn, hsm, hrn, hrm⟩ :=
    exploreR_spec_of_not_exhausted (succAllEC_spec T P) (searchR_E hT hb) hex
  have hinj : ∀ x, ReachE (allX P) (tieOfX (allX P) T) P x →
      ∀ y, ReachE (allX P) (tieOfX (allX P) T) P y → x.G = y.G → x = y :=
    fun x hx y hy h => ReachE.eq_of_abs_eq hT hb hx hy h
  refine ⟨hrn.map_on fun x hx y hy h => hinj x ((hrm x).mp hx).1 y ((hrm y).mp hy).1 h, hrm,
    fun G => ?_, hsn.map_on fun x hx y hy h => hinj x ((hsm x).mp hx) y ((hsm y).mp hy) h, hsm⟩
  constructor
  · intro hG
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hG
    exact reported_mem_semE ((hrm c).mp hc).1 ((hrm c).mp hc).2
  · intro hG
    obtain ⟨c, hc, hcG, hn⟩ := completeE hT hb (allX_extensible P) hG
    exact List.mem_map.mpr ⟨c, (hrm c).mpr ⟨hc, hn⟩, hcG⟩

/-- **The specification of the executable explorer with exclusive accesses**: with a fuel of at
least the number of reachable configurations, the run does not report exhaustion, and the
conclusions of `exploreAllEC_spec_of_not_exhausted` hold. -/
theorem exploreAllEC_spec (T : Sel Q) {P : XProg Q} {k : ℕ} (hb : P.Bounded k) {fuel : ℕ}
    (hfuel : {c | ReachE (allX P) (tieOfX (allX P) T) P c}.ncard ≤ fuel) :
    (exploreAllEC T P fuel).exhausted = false ∧
      ((exploreAllEC T P fuel).reported.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreAllEC T P fuel).reported ↔
        ReachE (allX P) (tieOfX (allX P) T) P c ∧ (allX P).nextE P c.G = none) ∧
      (∀ G, G ∈ (exploreAllEC T P fuel).reported.map Config.G ↔ (allX P).SemE P.toProgram G) ∧
      ((exploreAllEC T P fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreAllEC T P fuel).seen ↔ ReachE (allX P) (tieOfX (allX P) T) P c) := by
  have hex : (exploreAllEC T P fuel).exhausted = false :=
    exploreR_not_exhausted (succAllEC_spec T P) (searchR_E (tieQ9E_tieOfX (allX P) T) hb)
      (reachE_finite hb) hfuel
  exact ⟨hex, exploreAllEC_spec_of_not_exhausted T hb hex⟩

/-- A run without exhaustion that reports `N` configurations counts the semantics. -/
theorem semAllE_ncard_of_run (T : Sel Q) {P : XProg Q} {k : ℕ} (hb : P.Bounded k) {fuel N : ℕ}
    (h : (exploreAllEC T P fuel).exhausted = false ∧
      (exploreAllEC T P fuel).reported.length = N) :
    {G | (allX P).SemE P.toProgram G}.ncard = N := by
  classical
  obtain ⟨hnd, -, hsem, -⟩ := exploreAllEC_spec_of_not_exhausted T hb h.1
  have hset : {G | (allX P).SemE P.toProgram G} =
      (((exploreAllEC T P fuel).reported.map Config.G).toFinset : Set (Graph Q)) := by
    ext G
    simp only [Set.mem_setOf_eq, Finset.mem_coe, List.mem_toFinset]
    exact (hsem G).symm
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map, h.2]

end Excl

end Mixed.Pf
