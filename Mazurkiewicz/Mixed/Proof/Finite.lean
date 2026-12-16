import Mazurkiewicz.Mixed.Proof.Branch
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Card

/-!
# Mixed: finiteness and termination (Must's `reach_finite`)

* `exec_finite`: for every `k`, the well-formed executions of `P` with `k` events form a finite
  set (each is a smaller one plus a `porf`-maximal event, with its sources, outcome and `co`
  position from finite lists). Must proves the same through its executable level enumeration
  `lvl` (`EnumSpec.lean`), which is tied to Must's graphs; this is a set-level proof.
* `reachX_finite` (Must's `reach_finite`): a bounded program has finitely many reachable
  configurations (`ReachX.eq_of_abs_eq` makes `Config.G` injective on them).
* `stepX_wf` (termination): there is no infinite sequence of algorithmic steps from the initial
  configuration: the converse of `StepX` is well-founded on the reachable configurations.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : Model Q} {P : Program Q} {tie : Tie Q}

/-- `X` with `e` added with sources `src`, `msrc`, outcome `out`, a write at position `wp`. -/
def Graph.addFull (X : Graph Q) (e : Ev Q) (src : Option (Src Q)) (msrc : Option (MSrc Q))
    (out : Option Val) (wp : MSrc Q) : Graph Q where
  events := insert e X.events
  rf := Function.update X.rf e src
  mrf := Function.update X.mrf e msrc
  nd := Function.update X.nd e out
  co := fun x => if e.IsWriteOf x then placeAfter (X.co x) e wp else X.co x

/-- A well-formed graph is the graph without one of its events plus that event. -/
theorem Graph.Wf.eq_addFull {G : Graph Q} (hG : G.Wf) {m : Ev Q} (hm : m ∈ G.events) :
    ∃ wp, (wp = .init ∨ ∃ p ∈ G.events.erase m, wp = .w p) ∧
      G = (G.restrict (G.events.erase m)).addFull m (G.rf m) (G.mrf m) (G.nd m) wp := by
  set E := G.events.erase m with hE
  have hmE : m ∉ E := Finset.notMem_erase m G.events
  have hins : insert m E = G.events := Finset.insert_erase hm
  have hself : ∀ y, (G.co y).filter (fun z => decide (z ∈ insert m E)) = G.co y := fun y =>
    List.filter_eq_self.mpr fun z hz => by rw [hins]; simp [hG.co_sub hz]
  obtain ⟨wp, hwp, hco⟩ : ∃ wp, (wp = .init ∨ ∃ p ∈ E, wp = .w p) ∧
      ∀ y, m.IsWriteOf y → G.co y = placeAfter ((G.restrict E).co y) m wp := by
    by_cases hw : ∃ y, m.IsWriteOf y
    · obtain ⟨y, hy⟩ := hw
      obtain ⟨wp, hv, h⟩ := exists_pos_filter_insert hG hm hy hmE
      refine ⟨wp, ?_, fun y' hy' => ?_⟩
      · cases wp with
        | init => exact Or.inl rfl
        | w p =>
          refine Or.inr ⟨p, ?_, rfl⟩
          have hp : p ∈ (G.restrict E).co y := hv
          rw [restrict_co] at hp
          exact (Finset.mem_inter.mp (Finset.mem_inter.mpr
            ⟨hG.co_sub (List.mem_filter.mp hp).1, by simpa using (List.mem_filter.mp hp).2⟩)).2
      · have hyy : y' = y := hy'.loc_eq hy
        subst hyy
        rw [← hself y', h]
        rfl
    · exact ⟨.init, Or.inl rfl, fun y hy => absurd ⟨y, hy⟩ hw⟩
  refine ⟨wp, hwp, ?_⟩
  have hsupp := hG.supp
  apply Graph.ext
  · show G.events = insert m (G.events ∩ E)
    rw [Finset.inter_eq_right.mpr (Finset.erase_subset m G.events), hins]
  · funext y
    show G.rf y = Function.update (fun e => if e ∈ E then G.rf e else none) m (G.rf m) y
    by_cases hy : y = m
    · subst hy; simp
    · rw [Function.update_of_ne hy]
      by_cases hyE : y ∈ E
      · simp [hyE]
      · have : y ∉ G.events := fun h => hyE (Finset.mem_erase.mpr ⟨hy, h⟩)
        simp [hyE, (hsupp.1 y this).1]
  · funext y
    show G.mrf y = Function.update (fun e => if e ∈ E then G.mrf e else none) m (G.mrf m) y
    by_cases hy : y = m
    · subst hy; simp
    · rw [Function.update_of_ne hy]
      by_cases hyE : y ∈ E
      · simp [hyE]
      · have : y ∉ G.events := fun h => hyE (Finset.mem_erase.mpr ⟨hy, h⟩)
        simp [hyE, (hsupp.1 y this).2.1]
  · funext y
    show G.nd y = Function.update (fun e => if e ∈ E then G.nd e else none) m (G.nd m) y
    by_cases hy : y = m
    · subst hy; simp
    · rw [Function.update_of_ne hy]
      by_cases hyE : y ∈ E
      · simp [hyE]
      · have : y ∉ G.events := fun h => hyE (Finset.mem_erase.mpr ⟨hy, h⟩)
        simp [hyE, (hsupp.1 y this).2.2]
  · funext y
    show G.co y = if m.IsWriteOf y then placeAfter ((G.restrict E).co y) m wp else (G.restrict E).co y
    split_ifs with hy
    · exact hco y hy
    · rw [restrict_co]
      refine (List.filter_eq_self.mpr fun z hz => ?_).symm
      have hzm : z ≠ m := fun h => hy (h ▸ ((hG.co_mem y z).mp hz).2)
      simpa [hE, Finset.mem_erase, hzm] using hG.co_sub hz

/-- A nonempty well-formed graph has a `porf`-maximal event. -/
theorem Graph.Wf.exists_porf_max {G : Graph Q} (hG : G.Wf) (hne : G.events.Nonempty) :
    ∃ m ∈ G.events, ∀ b, ¬ G.porfStep m b := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image G.events
    (fun x => (G.events.filter (fun a => G.porf a x)).card) hne
  refine ⟨m, hm, fun b hb => ?_⟩
  have hbE := (hG.mem_of_porfStep hb).2
  have hlt : (G.events.filter (fun a => G.porf a m)).card <
      (G.events.filter (fun a => G.porf a b)).card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun a ha => ?_, fun h => ?_⟩)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨h1, h2.tail hb⟩
    · have : m ∈ G.events.filter (fun a => G.porf a b) := Finset.mem_filter.mpr ⟨hm, .single hb⟩
      rw [← h] at this
      exact hG.porf_irrefl m (Finset.mem_filter.mp this).2
  exact absurd (hmax b hbE) (not_le.mpr hlt)

open Classical in
/-- The finitely many one-event extensions of `X` considered by `exec_finite`. -/
noncomputable def extList (P : Program Q) (X : Graph Q) : List (Graph Q) :=
  (P.threads.filterMap (fun t => P.nextEv X t)).flatMap fun m =>
    ((none :: some .bot :: X.events.toList.map (fun s => some (Src.snd s)))).flatMap fun src =>
      ((none :: some .init :: X.events.toList.map (fun w => some (MSrc.w w)))).flatMap fun msrc =>
        ((none :: m.ndSet.toList.map some)).flatMap fun out =>
          ((.init :: X.events.toList.map MSrc.w)).map fun wp => X.addFull m src msrc out wp

/-- **Finiteness of executions**: the well-formed executions of `P` with `k` events. -/
theorem exec_finite (k : ℕ) : {G : Graph Q | G.Wf ∧ P.Exec G ∧ G.events.card = k}.Finite := by
  induction k with
  | zero =>
    refine (Set.finite_singleton (Graph.empty : Graph Q)).subset ?_
    rintro G ⟨hG, -, hk⟩
    rw [Set.mem_singleton_iff]
    have he : G.events = ∅ := Finset.card_eq_zero.mp hk
    refine hG.ext Graph.empty_wf (by rw [he]; rfl) (by simp [he]) (by simp [he]) (by simp [he]) ?_
    funext x
    refine List.eq_nil_iff_forall_not_mem.mpr fun z hz => ?_
    have := hG.co_sub hz
    rw [he] at this
    exact absurd this (Finset.notMem_empty z)
  | succ k ih =>
    refine (ih.biUnion fun X _ => (extList P X).finite_toSet).subset ?_
    rintro G ⟨hG, hE, hk⟩
    have hne : G.events.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm, hmax⟩ := hG.exists_porf_max hne
    set E := G.events.erase m with hEdef
    have hclosed : G.Closed E := fun a b hab _ => by
      have ha := (hG.mem_of_porfStep hab).1
      have ham : a ≠ m := fun h => hmax b (h ▸ hab)
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨ha, Finset.mem_erase.mpr ⟨ham, ha⟩⟩)
    have hXw : (G.restrict E).Wf := hG.restrict hclosed
    have hXe : P.Exec (G.restrict E) := P.exec_restrict hE fun a b hab hb => by
      refine Finset.mem_erase.mpr ⟨fun h => ?_, hab.1⟩
      subst h
      exact hmax b (Or.inl hab)
    have hXk : (G.restrict E).events.card = k := by
      rw [restrict_events, Finset.inter_eq_right.mpr (Finset.erase_subset m G.events),
        Finset.card_erase_of_mem hm, hk]
      rfl
    obtain ⟨wp, hwp, hGeq⟩ := hG.eq_addFull hm
    refine Set.mem_biUnion (x := G.restrict E) ⟨hXw, hXe, hXk⟩ ?_
    have hXev : (G.restrict E).events = E := by
      rw [restrict_events, Finset.inter_eq_right.mpr (Finset.erase_subset m G.events)]
    have hnext : P.nextEv (G.restrict E) m.tid = some m :=
      nextEv_restrict hG hE hm (Finset.notMem_erase m _)
        (fun a ha => Finset.mem_erase.mpr ⟨fun h => lt_irrefl _ (h ▸ ha).2.2.2, ha.1⟩)
        (fun b _ hb => hmax b (Or.inl hb))
    show G ∈ extList P (G.restrict E)
    unfold extList
    simp only [List.mem_flatMap, List.mem_filterMap, List.mem_map, List.mem_cons,
      Finset.mem_toList]
    refine ⟨m, ⟨m.tid, hG.tid_mem_threads hE hm, hnext⟩, G.rf m, ?_, G.mrf m, ?_, G.nd m, ?_,
      wp, ?_, hGeq.symm⟩
    · rcases h : G.rf m with _ | _ | s
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨s, ?_, rfl⟩)
        obtain ⟨hs, -, -, -, hne'⟩ := hG.reads_kind (Or.inl h)
        rw [hXev]
        exact Finset.mem_erase.mpr ⟨hne', hs⟩
    · rcases h : G.mrf m with _ | _ | w
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨w, ?_, rfl⟩)
        obtain ⟨hw, -, -, -, hne'⟩ := hG.reads_kind (Or.inr h)
        rw [hXev]
        exact Finset.mem_erase.mpr ⟨hne', hw⟩
    · rcases h : G.nd m with _ | v
      · exact Or.inl rfl
      · exact Or.inr ⟨v, hG.nd_mem m v h, rfl⟩
    · rcases hwp with rfl | ⟨p, hp, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨p, by rw [hXev]; exact hp, rfl⟩

/-- **Finiteness** (Must's `reach_finite`): a bounded program has finitely many reachable
configurations. -/
theorem reachX_finite (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n) :
    {c : Config Q | ReachX M tie P c}.Finite := by
  have hGs : {G : Graph Q | ∃ k ∈ Finset.range (P.threads.length * n + 1),
      G.Wf ∧ P.Exec G ∧ G.events.card = k}.Finite := by
    refine (Set.Finite.biUnion (Finset.finite_toSet (Finset.range (P.threads.length * n + 1)))
      fun k _ => exec_finite (P := P) k).subset ?_
    rintro G ⟨k, hk, h⟩
    exact Set.mem_biUnion (Finset.mem_coe.mpr hk) h
  refine Set.Finite.of_finite_image (f := Config.G) (hGs.subset ?_) ?_
  · rintro _ ⟨c, hcR, rfl⟩
    have hi := ReachX.sound (show ReachX M tie P c from hcR)
    have hle := card_le_of_bounded hi.wf hi.exec hb
    exact ⟨c.G.events.card, Finset.mem_range.mpr (by omega), hi.wf, hi.exec, rfl⟩
  · intro x hx y hy h
    exact ReachX.eq_of_abs_eq hT hb hx hy h

/-! ### Termination for a scheduler, without uniqueness -/

section Sched

variable {M : ModelX Q} {next : Graph Q → Option (Ev Q)} {pend : Graph Q → Ev Q → Prop}

theorem ReachN.invE (hS : SchedSel M P pend next) {c : Config Q} (h : ReachN M tie next c) :
    c.InvE M P := by
  induction h with
  | refl => exact Config.inv_init
  | tail _ hs ih => exact StepN.invE hS hs ih

/-- **Finiteness without uniqueness**: a bounded program has finitely many reachable
configurations for a scheduler. A configuration is determined by its graph and its order, and its
order lists the events of its graph without repetition, so it is one of finitely many
permutations. -/
theorem reachN_finite (hS : SchedSel M P pend next) {n : ℕ} (hb : P.Bounded n) :
    {c : Config Q | ReachN M tie next c}.Finite := by
  have hGs : {G : Graph Q | ∃ k ∈ Finset.range (P.threads.length * n + 1),
      G.Wf ∧ P.Exec G ∧ G.events.card = k}.Finite := by
    refine (Set.Finite.biUnion (Finset.finite_toSet (Finset.range (P.threads.length * n + 1)))
      fun k _ => exec_finite (P := P) k).subset ?_
    rintro G ⟨k, hk, h⟩
    exact Set.mem_biUnion (Finset.mem_coe.mpr hk) h
  have hT : (⋃ G ∈ {G : Graph Q | ∃ k ∈ Finset.range (P.threads.length * n + 1),
      G.Wf ∧ P.Exec G ∧ G.events.card = k},
      (fun l => (G, l)) '' {l : List (Ev Q) | l ∈ G.events.toList.permutations}).Finite :=
    Set.Finite.biUnion hGs fun G _ => (List.finite_toSet _).image _
  refine Set.Finite.of_finite_image (f := fun c : Config Q => (c.G, c.order)) (hT.subset ?_) ?_
  · rintro _ ⟨c, hcR, rfl⟩
    have hi := ReachN.invE hS (show ReachN M tie next c from hcR)
    have hle := card_le_of_bounded hi.wf hi.exec hb
    refine Set.mem_biUnion (x := c.G)
      ⟨c.G.events.card, Finset.mem_range.mpr (by omega), hi.wf, hi.exec, rfl⟩ ⟨c.order, ?_, rfl⟩
    change c.order ∈ c.G.events.toList.permutations
    rw [List.mem_permutations]
    exact (List.perm_ext_iff_of_nodup hi.nodup (Finset.nodup_toList _)).mpr fun a => by
      rw [hi.mem, Finset.mem_toList]
  · intro x _ y _ h
    exact Config.eq_of_G_order (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- A nonempty chain of steps. -/
theorem stepSeq_of_transGen {a b : Config Q} (h : TransGen (StepN M tie next) a b) :
    ∃ S, S ≠ [] ∧ StepSeqN M tie next a S b := by
  induction h with
  | single h => exact ⟨[_], List.cons_ne_nil _ _, .single h⟩
  | tail _ h ih =>
    obtain ⟨S, -, hS⟩ := ih
    exact ⟨S ++ [_], by simp, hS.append (.single h)⟩

/-- No configuration with the invariant is reached from itself by a nonempty chain of steps
(the frozen argument, `StepSeqN.eq_nil_of_graph_eq`). -/
theorem StepN.transGen_irrefl (hS : SchedSel M P pend next) (hT : TieQ9E M tie) {a : Config Q}
    (ha : a.InvE M P) : ¬ TransGen (StepN M tie next) a a := by
  intro h
  obtain ⟨S, hne, hS'⟩ := stepSeq_of_transGen h
  exact hne (StepSeqN.eq_nil_of_graph_eq hS hT ha hS' rfl)

/-- **Termination for a scheduler**: the converse of `StepN` is well-founded on the reachable
configurations of a bounded program. -/
theorem stepN_wf (hS : SchedSel M P pend next) (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n) :
    WellFounded (fun b a : {c : Config Q // ReachN M tie next c} => StepN M tie next a.1 b.1) := by
  haveI : Finite {c : Config Q // ReachN M tie next c} := (reachN_finite hS hb).to_subtype
  let R : {c : Config Q // ReachN M tie next c} → {c : Config Q // ReachN M tie next c} → Prop :=
    fun b a => TransGen (StepN M tie next) a.1 b.1
  haveI : IsTrans _ R := ⟨fun a b c h1 h2 => h2.trans h1⟩
  haveI : Std.Irrefl R := ⟨fun a h => StepN.transGen_irrefl hS hT (ReachN.invE hS a.2) h⟩
  exact Subrelation.wf (fun h => TransGen.single h) (Finite.wellFounded_of_trans_of_irrefl R)

end Sched

/-- No configuration with the invariant is reached from itself by a nonempty chain of steps. -/
theorem StepX.transGen_irrefl (hT : TieQ9 M tie) {a : Config Q} (ha : a.Inv M P) :
    ¬ TransGen (StepX M tie P) a a := by
  intro h
  obtain ⟨S, hne, hS⟩ := stepSeq_of_transGen h
  exact hne (StepSeqN.eq_nil_of_graph_eq (schedSel_nextP M.toModelX P) hT ha hS rfl)

/-- **Termination**: for a bounded program, the converse of `StepX` is well-founded on the
reachable configurations (no infinite sequence of algorithmic steps from the initial
configuration). -/
theorem stepX_wf (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n) :
    WellFounded (fun b a : {c : Config Q // ReachX M tie P c} => StepX M tie P a.1 b.1) := by
  haveI : Finite {c : Config Q // ReachX M tie P c} := (reachX_finite hT hb).to_subtype
  let R : {c : Config Q // ReachX M tie P c} → {c : Config Q // ReachX M tie P c} → Prop :=
    fun b a => TransGen (StepX M tie P) a.1 b.1
  haveI : IsTrans _ R := ⟨fun a b c h1 h2 => h2.trans h1⟩
  haveI : Std.Irrefl R := ⟨fun a h => StepX.transGen_irrefl hT (ReachX.sound a.2) h⟩
  exact Subrelation.wf (fun h => TransGen.single h) (Finite.wellFounded_of_trans_of_irrefl R)

end Mixed.Pf

#print axioms Mixed.Pf.exec_finite
#print axioms Mixed.Pf.reachX_finite
#print axioms Mixed.Pf.stepX_wf
#print axioms Mixed.Pf.reachN_finite
#print axioms Mixed.Pf.stepN_wf
