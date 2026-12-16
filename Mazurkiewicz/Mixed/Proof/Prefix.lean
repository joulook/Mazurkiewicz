import Mazurkiewicz.Mixed.Proof.Inv
import Mazurkiewicz.Trust.Complete
import Mazurkiewicz.Trust.Explore

/-!
# Mixed: the prefix order with coherence, `PrefixExtension`, next prefixes

Mirrors `Must/Prefix.lean`, `Must/PrefixExt.lean` (A.13) and the first half of
`Must/PrefixNext.lean` (A.14), with the memory components (`Pfx`, `Prot` and
`prefixExt` carry `co`). Here `G ⊑ G'` is the restriction of `G'` to a `porf`-closed set, and the
restriction filters `co`: a prefix carries the coherence order of the larger graph restricted to
its writes (`IsPrefixOf.co_eq`).

* Closure tools and `IsPrefixOf` facts (Must's `OpsMore`, `AlgSound`, `Prefix`).
* `Pfx`, `SPfx` and their order facts (Must's).
* `prefixExt Gs Gt e = Gt|(Gs.E ∪ Gt.pred e)` (Must's), with `mrf` and `co` of `Gt`.
* Next events: `mem_of_po_next`, `porfStep_next` (a causal step into the next event comes from
  `Gs`, or is its message or memory source), `Pfx.eq_nextEv`.
* The common step of A.14 with coherence: adding an event `x` of `Gt` whose causal steps come
  from `X ⊑ Gt`: a non-write with its sources in `Gt` (`Pfx.add_eq`), a write at its position in
  `Gt` relative to the writes of `X` (`Pfx.addAt_eq`, the position is unique:
  `addAt_pos_unique`, by Trust's `List.insertAfter_inj`, `List.cons_ne_insertAfter`); the result
  is a non-revisit step of the algorithm (`Pfx.stepX_of_next`).
* Case 1 (`next_prefix_case1X`); the facts of Case 2 for a read whose write is outside `Gs`
  (`case2_factsW`), `case2_nextEv_p₀` (the producer is the next event of its thread in `G_p`), and
  the several-reader lemmas `case2_unreadX`, `case2_readers_outX`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : ModelX Q} {P : Program Q}

namespace Graph

variable {G G' G'' X Y F : Graph Q}

/-! ### Causal predecessors and closure tools -/

open Classical in
/-- The strict causal predecessors of `e` (Must's `pred`). -/
noncomputable def pred (G : Graph Q) (e : Ev Q) : Finset (Ev Q) :=
  G.events.filter (fun a => G.porf a e)

theorem mem_pred {a e : Ev Q} : a ∈ G.pred e ↔ a ∈ G.events ∧ G.porf a e := by
  classical
  unfold pred
  rw [Finset.mem_filter]

/-- Must's `Wf.closed_pred`. -/
theorem Wf.closed_pred (hG : G.Wf) (e : Ev Q) : G.Closed (G.pred e) := by
  intro a b hab hb
  have hb := Finset.mem_coe.mp hb
  have hbe := (mem_pred.mp (Finset.mem_inter.mp hb).2).2
  have ha := (hG.mem_of_porfStep hab).1
  exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨ha, mem_pred.mpr ⟨ha, TransGen.head hab hbe⟩⟩)

/-- Must's `closed_union`. -/
theorem closed_union {A B : Finset (Ev Q)} (hA : G.Closed A) (hB : G.Closed B) :
    G.Closed (A ∪ B) := by
  intro a b hab hb
  have hb := Finset.mem_coe.mp hb
  rw [Finset.mem_inter, Finset.mem_union] at hb
  rcases hb with ⟨hbG, hbA | hbB⟩
  · have h := Finset.mem_inter.mp
      (Finset.mem_coe.mp (hA hab (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hbG, hbA⟩))))
    exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨h.1, Finset.mem_union_left _ h.2⟩)
  · have h := Finset.mem_inter.mp
      (Finset.mem_coe.mp (hB hab (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hbG, hbB⟩))))
    exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨h.1, Finset.mem_union_right _ h.2⟩)

/-- Must's `closed_insert`. -/
theorem closed_insert (hG : G.Wf) {A : Finset (Ev Q)} (hA : G.Closed A) {e : Ev Q}
    (he : ∀ a, G.porfStep a e → a ∈ A) : G.Closed (insert e A) := by
  intro a b hab hb
  have hb := Finset.mem_inter.mp (Finset.mem_coe.mp hb)
  have ha := (hG.mem_of_porfStep hab).1
  rcases Finset.mem_insert.mp hb.2 with rfl | hbA
  · exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨ha, Finset.mem_insert_of_mem (he a hab)⟩)
  · have h := Finset.mem_inter.mp
      (Finset.mem_coe.mp (hA hab (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hb.1, hbA⟩))))
    exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨ha, Finset.mem_insert_of_mem h.2⟩)

/-- The events of a well-formed graph are closed. -/
theorem Wf.closed_events (hG : G.Wf) : G.Closed G.events := by
  intro a b hab _
  have ha := (hG.mem_of_porfStep hab).1
  exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨ha, ha⟩)

/-! ### Prefixes -/

theorem IsPrefixOf.events_subset (h : G'.IsPrefixOf G) : G'.events ⊆ G.events := by
  obtain ⟨E, -, rfl⟩ := h
  exact Finset.inter_subset_left

theorem IsPrefixOf.rf_eq (h : G'.IsPrefixOf G) {e : Ev Q} (he : e ∈ G'.events) :
    G'.rf e = G.rf e := by
  obtain ⟨E, -, rfl⟩ := h
  simp only [restrict_rf, (Finset.mem_inter.mp he).2, ↓reduceIte]

theorem IsPrefixOf.mrf_eq (h : G'.IsPrefixOf G) {e : Ev Q} (he : e ∈ G'.events) :
    G'.mrf e = G.mrf e := by
  obtain ⟨E, -, rfl⟩ := h
  simp only [restrict_mrf, (Finset.mem_inter.mp he).2, ↓reduceIte]

theorem IsPrefixOf.nd_eq (h : G'.IsPrefixOf G) {e : Ev Q} (he : e ∈ G'.events) :
    G'.nd e = G.nd e := by
  obtain ⟨E, -, rfl⟩ := h
  simp only [restrict_nd, (Finset.mem_inter.mp he).2, ↓reduceIte]

/-- A prefix carries the coherence order of the larger graph restricted to its writes. -/
theorem IsPrefixOf.co_eq (hG : G.Supp) (h : G'.IsPrefixOf G) (x : Loc) :
    G'.co x = (G.co x).filter (fun y => decide (y ∈ G'.events)) := by
  obtain ⟨E, -, rfl⟩ := h
  simp only [restrict_co, restrict_events]
  exact List.filter_congr fun y hy => by simp [hG.2 x y hy]

theorem IsPrefixOf.porf_le (h : G'.IsPrefixOf G) {a b : Ev Q} (hab : G'.porf a b) :
    G.porf a b := by
  obtain ⟨E, -, rfl⟩ := h
  exact porf_restrict_le E hab

/-- `porf` of a prefix into one of its events is `porf` of the larger graph. -/
theorem IsPrefixOf.porf_iff (h : G'.IsPrefixOf G) {a b : Ev Q} (hb : b ∈ G'.events) :
    G'.porf a b ↔ G.porf a b := by
  obtain ⟨E, hE, rfl⟩ := h
  exact porf_restrict_iff hE hb

/-- The events of a prefix form a closed set of the larger graph. -/
theorem IsPrefixOf.closed_events (h : G.IsPrefixOf G') : G'.Closed G.events := by
  obtain ⟨E, hE, rfl⟩ := h
  intro a b hab hb
  have hb := Finset.mem_coe.mp hb
  rw [Finset.mem_inter, restrict_events, Finset.mem_inter] at hb
  have := Finset.mem_coe.mp (hE hab (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hb.1, hb.2.2⟩)))
  refine Finset.mem_coe.mpr ?_
  rw [Finset.mem_inter, restrict_events]
  exact ⟨(Finset.mem_inter.mp this).1, this⟩

/-- A prefix of a graph with `Supp` is the restriction of that graph to the prefix's events. -/
theorem IsPrefixOf.eq_restrict (hG' : G'.Supp) (h : G.IsPrefixOf G') :
    G = G'.restrict G.events := by
  obtain ⟨E, -, rfl⟩ := h
  rw [restrict_events]
  exact hG'.restrict_congr fun x hx => by simp [hx]

/-- Restriction to a superset of the events is the identity (Must's `Wf.restrict_of_subset`). -/
theorem Wf.restrict_of_subset (hG : G.Wf) {E : Finset (Ev Q)} (h : G.events ⊆ E) :
    G.restrict E = G := by
  rw [hG.supp.restrict_congr (E' := G.events) fun x hx => ⟨fun _ => hx, fun _ => h hx⟩]
  exact hG.restrict_self

theorem Wf.isPrefixOf_refl (hG : G.Wf) : G.IsPrefixOf G :=
  ⟨G.events, hG.closed_events, hG.restrict_self.symm⟩

theorem IsPrefixOf.trans (h₁ : G''.IsPrefixOf G') (h₂ : G'.IsPrefixOf G) : G''.IsPrefixOf G := by
  obtain ⟨E, hE, rfl⟩ := h₂
  obtain ⟨E', hE', rfl⟩ := h₁
  refine ⟨E ∩ E', fun a b hab hb => ?_, restrict_restrict G E E'⟩
  have hb := Finset.mem_inter.mp (Finset.mem_coe.mp hb)
  have hbE := Finset.mem_inter.mp hb.2
  have haE := Finset.mem_inter.mp (Finset.mem_coe.mp
    (hE hab (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hb.1, hbE.1⟩))))
  have hab' : (G.restrict E).porfStep a b := by
    rw [porfStep_restrict_eq hE]
    exact ⟨hab, Finset.mem_coe.mpr (Finset.mem_inter.mpr haE),
      Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hb.1, hbE.1⟩)⟩
  have h' := Finset.mem_inter.mp (Finset.mem_coe.mp (hE' hab' (Finset.mem_coe.mpr
    (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hb.1, hbE.1⟩, hbE.2⟩))))
  exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨haE.1, Finset.mem_inter.mpr ⟨haE.2, h'.2⟩⟩)

theorem IsPrefixOf.antisymm (hG : G.Wf) (h₁ : G'.IsPrefixOf G) (h₂ : G.IsPrefixOf G') :
    G' = G := by
  have hev : G'.events = G.events :=
    Finset.Subset.antisymm h₁.events_subset h₂.events_subset
  rw [h₁.eq_restrict hG.supp, hev, hG.restrict_self]

/-- A prefix different from a well-formed graph has strictly fewer events. -/
theorem IsPrefixOf.card_lt (hG : G.Wf) (h : G'.IsPrefixOf G) (hne : G' ≠ G) :
    G'.events.card < G.events.card := by
  have hsub := h.events_subset
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hev => hne ?_⟩)
  rw [h.eq_restrict hG.supp, hev, hG.restrict_self]

/-- The empty graph is a prefix of every graph. -/
theorem empty_isPrefixOf (G : Graph Q) : Graph.empty.IsPrefixOf G := by
  refine ⟨∅, fun a b _ hb => ?_, ?_⟩
  · simp at hb
  · apply Graph.ext <;> simp [Graph.empty, Graph.restrict]

/-- Must's `IsPrefixOf.of_between`. -/
theorem IsPrefixOf.of_between (hF : F.Supp) (hX : X.IsPrefixOf F) (hY : Y.IsPrefixOf F)
    (hsub : X.events ⊆ Y.events) : X.IsPrefixOf Y := by
  have hXr := hX.eq_restrict hF
  have hcl := hX.closed_events
  obtain ⟨EY, -, rfl⟩ := hY
  refine ⟨X.events, fun a b hab hb => ?_, ?_⟩
  · have hb := Finset.mem_inter.mp (Finset.mem_coe.mp hb)
    have hb1 := Finset.mem_inter.mp hb.1
    have h := Finset.mem_inter.mp (Finset.mem_coe.mp (hcl (porfStep_restrict_le EY hab)
      (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hb1.1, hb.2⟩))))
    exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hsub h.2, h.2⟩)
  · rw [restrict_restrict]
    refine hXr.trans (hF.restrict_congr fun x _ =>
      ⟨fun h => ?_, fun h => (Finset.mem_inter.mp h).2⟩)
    have h' := hsub h
    rw [restrict_events, Finset.mem_inter] at h'
    exact Finset.mem_inter.mpr ⟨h'.2, h⟩

end Graph

/-- A prefix of an execution of `P` is an execution of `P`. -/
theorem Program.exec_of_isPrefixOf {G G' : Graph Q} (hE : P.Exec G') (hp : G.IsPrefixOf G') :
    P.Exec G := by
  obtain ⟨E, hE', rfl⟩ := hp
  refine Program.exec_restrict hE fun a b hab hb => ?_
  have := Finset.mem_coe.mp (hE' (Or.inl hab)
    (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hab.2.1, hb⟩)))
  exact (Finset.mem_inter.mp this).2

/-! ### `⊑` and `⊏` (Must's `Pfx`, `SPfx`) -/

/-- `G ⊑ G'`: `G`, `G'` are `M`-consistent executions of `P` and `G` is the restriction of `G'`
to a `porf`-closed set (coherence restricted). -/
structure Pfx (M : ModelX Q) (P : Program Q) (G G' : Graph Q) : Prop where
  /-- `G` is consistent -/
  cons : M.cons G
  /-- `G` is an execution of `P` -/
  exec : P.Exec G
  /-- `G'` is consistent -/
  cons' : M.cons G'
  /-- `G'` is an execution of `P` -/
  exec' : P.Exec G'
  /-- `G` is a causal prefix of `G'` -/
  pre : G.IsPrefixOf G'

/-- `G ⊏ G'`. -/
def SPfx (M : ModelX Q) (P : Program Q) (G G' : Graph Q) : Prop := Pfx M P G G' ∧ G ≠ G'

variable {G G' G'' X Y : Graph Q}

theorem ModelX.cons_of_isPrefixOf (hc : M.cons G') (hp : G.IsPrefixOf G') : M.cons G := by
  obtain ⟨E, hE, rfl⟩ := hp
  exact M.prefixClosed _ _ hc hE

theorem Pfx.of_isPrefixOf (hc : M.cons G') (hE : P.Exec G') (hp : G.IsPrefixOf G') :
    Pfx M P G G' :=
  ⟨ModelX.cons_of_isPrefixOf hc hp, Program.exec_of_isPrefixOf hE hp, hc, hE, hp⟩

theorem Pfx.wf (h : Pfx M P G G') : G.Wf := M.wf _ h.cons
theorem Pfx.wf' (h : Pfx M P G G') : G'.Wf := M.wf _ h.cons'
theorem Pfx.events_subset (h : Pfx M P G G') : G.events ⊆ G'.events := h.pre.events_subset
theorem Pfx.closed (h : Pfx M P G G') : G'.Closed G.events := h.pre.closed_events
theorem Pfx.rf_eq (h : Pfx M P G G') {x : Ev Q} (hx : x ∈ G.events) : G.rf x = G'.rf x :=
  h.pre.rf_eq hx
theorem Pfx.mrf_eq (h : Pfx M P G G') {x : Ev Q} (hx : x ∈ G.events) : G.mrf x = G'.mrf x :=
  h.pre.mrf_eq hx
theorem Pfx.nd_eq (h : Pfx M P G G') {x : Ev Q} (hx : x ∈ G.events) : G.nd x = G'.nd x :=
  h.pre.nd_eq hx
theorem Pfx.co_eq (h : Pfx M P G G') (x : Loc) :
    G.co x = (G'.co x).filter (fun y => decide (y ∈ G.events)) :=
  h.pre.co_eq h.wf'.supp x
theorem Pfx.eq_restrict (h : Pfx M P G G') : G = G'.restrict G.events :=
  h.pre.eq_restrict h.wf'.supp

theorem Pfx.refl (hc : M.cons G) (hE : P.Exec G) : Pfx M P G G :=
  ⟨hc, hE, hc, hE, (M.wf _ hc).isPrefixOf_refl⟩

theorem Pfx.trans (h₁ : Pfx M P G G') (h₂ : Pfx M P G' G'') : Pfx M P G G'' :=
  ⟨h₁.cons, h₁.exec, h₂.cons', h₂.exec', h₁.pre.trans h₂.pre⟩

theorem Pfx.antisymm (h₁ : Pfx M P G G') (h₂ : Pfx M P G' G) : G = G' :=
  IsPrefixOf.antisymm h₁.wf' h₁.pre h₂.pre

theorem Pfx.eq_of_subset (h : Pfx M P G G') (hs : G'.events ⊆ G.events) : G = G' := by
  rw [h.eq_restrict]
  exact h.wf'.restrict_of_subset hs

theorem Pfx.of_between {F : Graph Q} (hX : Pfx M P X F) (hY : Pfx M P Y F)
    (hsub : X.events ⊆ Y.events) : Pfx M P X Y :=
  ⟨hX.cons, hX.exec, hY.cons, hY.exec, IsPrefixOf.of_between hX.wf'.supp hX.pre hY.pre hsub⟩

theorem Pfx.eq_of_events_eq {F : Graph Q} (hX : Pfx M P X F) (hY : Pfx M P Y F)
    (h : X.events = Y.events) : X = Y := by
  rw [hX.eq_restrict, hY.eq_restrict, h]

theorem SPfx.pfx (h : SPfx M P G G') : Pfx M P G G' := h.1

theorem SPfx.card_lt (h : SPfx M P G G') : G.events.card < G'.events.card :=
  IsPrefixOf.card_lt h.1.wf' h.1.pre h.2

theorem sPfx_iff_exists :
    SPfx M P G G' ↔ Pfx M P G G' ∧ ∃ x ∈ G'.events, x ∉ G.events := by
  constructor
  · rintro ⟨h, hne⟩
    refine ⟨h, ?_⟩
    by_contra hall
    exact hne (h.eq_of_subset fun x hx => by_contra fun hxG => hall ⟨x, hx, hxG⟩)
  · rintro ⟨h, x, hx, hxG⟩
    exact ⟨h, fun he => hxG (he ▸ hx)⟩

theorem SPfx.trans_pfx (h₁ : SPfx M P G G') (h₂ : Pfx M P G' G'') : SPfx M P G G'' := by
  refine ⟨h₁.1.trans h₂, fun he => h₁.2 ?_⟩
  subst he
  exact h₁.1.antisymm h₂

theorem Pfx.trans_sPfx (h₁ : Pfx M P G G') (h₂ : SPfx M P G' G'') : SPfx M P G G'' := by
  refine ⟨h₁.trans h₂.1, fun he => h₂.2 ?_⟩
  subst he
  exact h₂.1.antisymm h₁

/-! ### `PrefixExtension` (Lemma A.13) -/

/-- `PrefixExtension(G_s, G_t, e) = G_t|(G_s.E ∪ G_t.pred e)` (Must's `prefixExt`). -/
noncomputable def prefixExt (Gs Gt : Graph Q) (e : Ev Q) : Graph Q :=
  Gt.restrict (Gs.events ∪ Gt.pred e)

variable {Gs Gt : Graph Q} {e a : Ev Q}

theorem closed_extSet (hGt : Gt.Wf) (hp : Gs.IsPrefixOf Gt) (e : Ev Q) :
    Gt.Closed (Gs.events ∪ Gt.pred e) :=
  closed_union hp.closed_events (hGt.closed_pred e)

theorem prefixExt_events (hsub : Gs.events ⊆ Gt.events) :
    (prefixExt Gs Gt e).events = Gs.events ∪ Gt.pred e := by
  unfold prefixExt
  rw [restrict_events]
  exact Finset.inter_eq_right.mpr (Finset.union_subset hsub fun x hx => (mem_pred.mp hx).1)

theorem mem_prefixExt (hsub : Gs.events ⊆ Gt.events) {x : Ev Q} :
    x ∈ (prefixExt Gs Gt e).events ↔ x ∈ Gs.events ∨ (x ∈ Gt.events ∧ Gt.porf x e) := by
  rw [prefixExt_events hsub, Finset.mem_union, mem_pred]

theorem Pfx.prefixExt_right (hp : Pfx M P Gs Gt) (e : Ev Q) : Pfx M P (prefixExt Gs Gt e) Gt :=
  Pfx.of_isPrefixOf hp.cons' hp.exec' ⟨_, closed_extSet hp.wf' hp.pre e, rfl⟩

theorem Pfx.prefixExt_left (hp : Pfx M P Gs Gt) (e : Ev Q) : Pfx M P Gs (prefixExt Gs Gt e) :=
  Pfx.of_between hp (hp.prefixExt_right e) (by
    rw [prefixExt_events hp.events_subset]
    exact Finset.subset_union_left)

theorem prefixExt_not_mem (hGt : Gt.Wf) (he : e ∉ Gs.events) :
    e ∉ (prefixExt Gs Gt e).events := by
  intro h
  unfold prefixExt at h
  rcases Finset.mem_union.mp (Finset.mem_inter.mp h).2 with h | h
  · exact he h
  · exact hGt.porf_irrefl e (mem_pred.mp h).2

/-! ### Next events of a thread -/

theorem nextEv_tid {G : Graph Q} {t : Tid} (h : P.nextEv G t = some e) : e.tid = t := by
  unfold Program.nextEv at h
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

theorem nextEv_of_nextP {M : Model Q} {G : Graph Q} (h : M.nextP P G = some e) : P.nextEv G e.tid = some e := by
  obtain ⟨t, ht⟩ := Model.exists_nextEv_of_nextP h
  rwa [nextEv_tid ht]

/-- A thread predecessor in `Gt` of the next event `e` of its thread in `Gs ⊆ Gt` is in `Gs`. -/
theorem mem_of_po_next (hGs : Gs.Wf) (hGt : Gt.Wf) (hsub : Gs.events ⊆ Gt.events)
    (hidx : e.idx = Gs.cnt e.tid) (hpo : Gt.po a e) : a ∈ Gs.events := by
  obtain ⟨ha, -, ht, hi⟩ := hpo
  obtain ⟨a', ha', hat, hai⟩ := (hGs.exists_idx_iff e.tid a.idx).mpr (hidx ▸ hi)
  rwa [hGt.idx_inj a' (hsub ha') a ha (hat.trans ht.symm) hai] at ha'

/-- A causal step of `Gt` into the next event `e` of its thread in `Gs` comes from `Gs`, or is
the edge from its message source or from its memory source. -/
theorem porfStep_next (hp : Pfx M P Gs Gt) (hidx : e.idx = Gs.cnt e.tid)
    (h : Gt.porfStep a e) :
    a ∈ Gs.events ∨ Gt.rf e = some (.snd a) ∨ Gt.mrf e = some (.w a) := by
  rcases h with hpo | ⟨-, hrf⟩ | ⟨-, hm⟩
  · exact Or.inl (mem_of_po_next hp.wf hp.wf' hp.events_subset hidx hpo)
  · exact Or.inr (Or.inl hrf)
  · exact Or.inr (Or.inr hm)

/-- An event of `Gt` with the identity of the next event `e` of thread `t` in `Gs ⊑ Gt` is `e`. -/
theorem Pfx.eq_nextEv (hp : Pfx M P Gs Gt) {t : Tid} (hn : P.nextEv Gs t = some e)
    {x : Ev Q} (hx : x ∈ Gt.events) (hxt : x.tid = t) (hxi : x.idx = Gs.cnt t) : x = e := by
  have hGs := hp.wf
  have hGt := hp.wf'
  have hsub := hp.events_subset
  have htr : Gt.traceBefore P.init t (Gs.cnt t) = Gs.trace P.init t := by
    unfold trace
    refine traceBefore_congr fun j hj => (retAt_congr (fun y h1 h2 => ?_)
      (fun y hy _ _ => ?_)).symm
    · refine ⟨fun h => hsub h, fun h => ?_⟩
      obtain ⟨y', hy', h1', h2'⟩ := (hGs.exists_idx_iff t y.idx).mpr (h2 ▸ hj)
      rwa [← hGt.idx_inj y' (hsub hy') y h (h1'.trans h1.symm) h2']
    · exact ⟨hp.rf_eq hy, hp.mrf_eq hy, hp.nd_eq hy⟩
  have hl := hp.exec' x hx
  rw [hxt, hxi, htr] at hl
  unfold Program.nextEv at hn
  rw [hl] at hn
  simp only [Option.map_some, Option.some.injEq] at hn
  rw [← hn]
  cases x
  simp_all

/-! ### The common step of A.14, with coherence -/

/-- Adding a non-write `x` of `Gt` with its sources and outcome in `Gt` to `X ⊑ Gt` gives the
restriction of `Gt` to `X.E ∪ {x}` (Must's `Pfx.add_eq`; `CoLast` is vacuous). -/
theorem Pfx.add_eq (hX : Pfx M P X Gt) {x : Ev Q} (hx : x ∈ Gt.events) (hxX : x ∉ X.events)
    (hxw : ¬ x.IsWrite) :
    X.add x (Gt.rf x) (Gt.mrf x) (Gt.nd x) = Gt.restrict (insert x X.events) := by
  calc X.add x (Gt.rf x) (Gt.mrf x) (Gt.nd x)
      = (Gt.restrict X.events).add x (Gt.rf x) (Gt.mrf x) (Gt.nd x) := by
        rw [← hX.eq_restrict]
    _ = Gt.restrict (insert x X.events) :=
        (restrict_add_self_iff hX.wf' hx hxX).mpr fun y hy => absurd hy.isWrite hxw

/-- The coherence list of `Gt|(E ∪ {x})` for a write `x ∉ E` of `Gt`: `x` placed immediately
after its `Gt`-predecessor among the writes of `E` (`init` if there is none). The list lemma is
Trust's `List.eq_cons_or_insertAfter_filter`. -/
theorem exists_pos_filter_insert (hGt : Gt.Wf) {E : Finset (Ev Q)} {x : Ev Q} {y : Loc}
    (hx : x ∈ Gt.events) (hxy : x.IsWriteOf y) (hxE : x ∉ E) :
    ∃ wp, ValidPos (Gt.restrict E) y wp ∧
      (Gt.co y).filter (fun z => decide (z ∈ insert x E)) =
        placeAfter ((Gt.co y).filter (fun z => decide (z ∈ E))) x wp := by
  set l := (Gt.co y).filter (fun z => decide (z ∈ insert x E)) with hl
  have hnd : l.Nodup := (hGt.co_nodup y).filter _
  have hxl : x ∈ l := List.mem_filter.mpr ⟨(hGt.co_mem y x).mpr ⟨hx, hxy⟩, by simp⟩
  have hfl : l.filter (fun b => decide (b ≠ x)) =
      (Gt.co y).filter (fun z => decide (z ∈ E)) := by
    rw [hl, List.filter_filter]
    refine List.filter_congr fun z _ => ?_
    by_cases hz : z = x
    · subst hz; simp [hxE]
    · simp [hz]
  rcases List.eq_cons_or_insertAfter_filter hnd hxl with h | ⟨p, hp, hpx, h⟩
  · refine ⟨.init, trivial, ?_⟩
    rw [hfl] at h
    exact h
  · refine ⟨.w p, ?_, ?_⟩
    · show p ∈ (Gt.restrict E).co y
      rw [restrict_co, ← hfl]
      exact List.mem_filter.mpr ⟨hp, by simpa using hpx⟩
    · rw [hfl] at h
      exact h

/-- Adding a write `x` of `Gt` to `X ⊑ Gt` at its position relative to the writes of `X` gives
the restriction of `Gt` to `X.E ∪ {x}`. -/
theorem Pfx.addAt_eq (hX : Pfx M P X Gt) {x : Ev Q} {y : Loc} (hx : x ∈ Gt.events)
    (hxX : x ∉ X.events) (hxy : x.IsWriteOf y) :
    ∃ wp, ValidPos X y wp ∧ X.addAt x wp = Gt.restrict (insert x X.events) := by
  have hGt := hX.wf'
  obtain ⟨wp, hv, hco⟩ := exists_pos_filter_insert hGt hx hxy hxX (E := X.events)
  have hXr := hX.eq_restrict
  refine ⟨wp, hXr ▸ hv, ?_⟩
  have hR : ¬ x.IsRead := hxy.not_isRead
  apply Graph.ext
  · simp only [Graph.addAt, restrict_events]
    ext z
    simp only [Finset.mem_insert, Finset.mem_inter]
    constructor
    · rintro (rfl | hz)
      · exact ⟨hx, Or.inl rfl⟩
      · exact ⟨hX.events_subset hz, Or.inr hz⟩
    · rintro ⟨-, h⟩
      exact h
  · funext z
    simp only [Graph.addAt, restrict_rf, Finset.mem_insert]
    by_cases hzx : z = x
    · subst hzx
      simp [hGt.rf_none (Or.inr hxy.isWrite.not_isRecv)]
    · rw [Function.update_of_ne hzx]
      by_cases hz : z ∈ X.events
      · simp [hz, hX.rf_eq hz]
      · simp [hzx, hz, hX.wf.rf_none (Or.inl hz)]
  · funext z
    simp only [Graph.addAt, restrict_mrf, Finset.mem_insert]
    by_cases hzx : z = x
    · subst hzx
      simp [hGt.mrf_none (Or.inr hR)]
    · rw [Function.update_of_ne hzx]
      by_cases hz : z ∈ X.events
      · simp [hz, hX.mrf_eq hz]
      · simp [hzx, hz, hX.wf.mrf_none (Or.inl hz)]
  · funext z
    simp only [Graph.addAt, restrict_nd, Finset.mem_insert]
    by_cases hzx : z = x
    · subst hzx
      simp [hGt.nd_none (Or.inr hxy.isWrite.not_isND)]
    · rw [Function.update_of_ne hzx]
      by_cases hz : z ∈ X.events
      · simp [hz, hX.nd_eq hz]
      · simp [hzx, hz, hX.wf.nd_none (Or.inl hz)]
  · funext z
    simp only [Graph.addAt, restrict_co]
    split_ifs with hz
    · rw [hxy.loc_eq hz] at hco
      rw [hX.co_eq z, ← hco]
    · rw [hX.co_eq z]
      refine List.filter_congr fun w hw => ?_
      have hwx : w ≠ x := fun h => hz (h ▸ ((hGt.co_mem z w).mp hw).2)
      simp [hwx]

/-- The position of a write added at a valid position is determined by the result. -/
theorem addAt_pos_unique {X : Graph Q} (hX : X.Wf) {x : Ev Q} {y : Loc} (hxX : x ∉ X.events)
    (hxy : x.IsWriteOf y) {wp wp' : MSrc Q} (hv : ValidPos X y wp) (hv' : ValidPos X y wp')
    (h : X.addAt x wp = X.addAt x wp') : wp = wp' := by
  have hco := congrArg (fun G => G.co y) h
  simp only [Graph.addAt, if_pos hxy] at hco
  have hxl : x ∉ X.co y := fun h' => hxX (hX.co_sub h')
  cases wp with
  | init =>
    cases wp' with
    | init => rfl
    | w p' => exact absurd hco (List.cons_ne_insertAfter hv' hxl)
  | w p =>
    cases wp' with
    | init => exact absurd hco.symm (List.cons_ne_insertAfter hv hxl)
    | w p' => rw [List.insertAfter_inj hv hv' hxl hco]

/-- Restriction to a set with one more event, closed under its causal steps, is below `Gt`. -/
theorem Pfx.pfx_insert (hX : Pfx M P X Gt) {x : Ev Q}
    (hst : ∀ a, Gt.porfStep a x → a ∈ X.events) :
    Pfx M P (Gt.restrict (insert x X.events)) Gt :=
  Pfx.of_isPrefixOf hX.cons' hX.exec' ⟨_, closed_insert hX.wf' hX.closed hst, rfl⟩

section Sched

variable {next : Graph Q → Option (Ev Q)} {pend : Graph Q → Ev Q → Prop}

/-- A non-revisit step of the search for the scheduler `next` from `c` to `c'` (`StepN.nr`,
`StepN.nrW`). -/
def StepNRN (M : ModelX Q) (next : Graph Q → Option (Ev Q)) (c c' : Config Q) : Prop :=
  (∃ e src msrc out, NrAddN M next c.G e src msrc out ∧ c' = c.add e src msrc out) ∨
    ∃ e x wp, next c.G = some e ∧ e.IsWriteOf x ∧ ValidPos c.G x wp ∧
      M.cons (c.G.addAt e wp) ∧ c' = c.addAt e wp

/-- A non-revisit step of the algorithm from `c` to `c'` (`StepX.nr`, `StepX.nrW`). -/
abbrev StepNR (M : Model Q) (P : Program Q) (c c' : Config Q) : Prop :=
  StepNRN M.toModelX (M.nextP P) c c'

theorem StepNRN.stepN {tie : Tie Q} {c c' : Config Q} (h : StepNRN M next c c') :
    StepN M tie next c c' := by
  rcases h with ⟨e, src, msrc, out, h, rfl⟩ | ⟨e, x, wp, h1, h2, h3, h4, rfl⟩
  · exact .nr h
  · exact .nrW h1 h2 h3 h4

theorem StepNR.stepX {M : Model Q} {tie : Tie Q} {c c' : Config Q} (h : StepNR M P c c') :
    StepX M tie P c c' := StepNRN.stepN h

/-- **The common step of A.14 with coherence.** For `X ⊑ Gt`, a configuration `c` with graph
`X`, and `x = next(X)` an event of `Gt` all of whose causal steps in `Gt` come from `X`: there is a
non-revisit step of the algorithm from `c` adding `x` (with its sources in `Gt`, a write at its
`Gt` position among the writes of `X`) to the configuration whose graph is `Gt|(X.E ∪ {x})`. -/
theorem Pfx.stepX_of_next (hS : SchedSel M P pend next) {c : Config Q} (hX : Pfx M P c.G Gt)
    {x : Ev Q} (hx : x ∈ Gt.events) (hn : next c.G = some x)
    (hst : ∀ a, Gt.porfStep a x → a ∈ c.G.events) :
    ∃ c', StepNRN M next c c' ∧ c'.order = c.order ++ [x] ∧
      c'.G = Gt.restrict (insert x c.G.events) := by
  have hGt := hX.wf'
  have hpfx := hX.pfx_insert hst
  have hidx := (hS.nextEv_of_next hn).2
  have hxX : x ∉ c.G.events := hX.wf.not_mem_of_idx_eq_cnt hidx
  by_cases hW : x.IsWrite
  · obtain ⟨y, hxy⟩ := hW.exists_loc
    obtain ⟨wp, hv, heq⟩ := hX.addAt_eq hx hxX hxy
    refine ⟨c.addAt x wp, Or.inr ⟨x, y, wp, hn, hxy, hv, ?_, rfl⟩, rfl, heq⟩
    rw [heq]
    exact hpfx.cons
  · have heq := hX.add_eq hx hxX hW
    refine ⟨c.add x (Gt.rf x) (Gt.mrf x) (Gt.nd x),
      Or.inl ⟨x, _, _, _, ⟨hn, ?_⟩, rfl⟩, rfl, heq⟩
    have hcons : M.cons (c.G.add x (Gt.rf x) (Gt.mrf x) (Gt.nd x)) := by
      rw [heq]
      exact hpfx.cons
    rcases x.cases_kind with hR | hS | hN | hL | hRd | hW'
    · refine Or.inr (Or.inl ⟨hR, hGt.mrf_none (Or.inr fun h => Ev.IsRead.not_isRecv h hR), hGt.nd_none (Or.inr hR.not_isND), ?_, hcons⟩)
      obtain ⟨s, hs⟩ := hGt.exists_rf hx hR
      cases s with
      | bot => exact Or.inl hs
      | snd s =>
        exact Or.inr ⟨s, (Graph.mem_S _).mpr ⟨hst s (Or.inr (Or.inl ⟨hx, hs⟩)),
          (hGt.rf_match _ _ hs).isSend⟩, hs⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hS, hGt.rf_none (Or.inr hS.not_isRecv),
        hGt.mrf_none (Or.inr fun h => h.not_isSend hS), hGt.nd_none (Or.inr hS.not_isND), hcons⟩)))
    · obtain ⟨v, hv⟩ := hGt.exists_nd hx hN
      exact Or.inl ⟨v, hN, hGt.nd_mem x v hv, hGt.rf_none (Or.inr hN.not_isRecv),
        hGt.mrf_none (Or.inr fun h => h.not_isND hN), hv⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hL, hGt.rf_none (Or.inr hL.not_isRecv),
        hGt.mrf_none (Or.inr fun h => h.not_isLoc hL), hGt.nd_none (Or.inr hL.not_isND)⟩)))
    · obtain ⟨y, hy⟩ := hRd.exists_loc
      refine Or.inr (Or.inr (Or.inl ⟨y, hy, hGt.rf_none (Or.inr hRd.not_isRecv),
        hGt.nd_none (Or.inr hRd.not_isND), ?_, hcons⟩))
      obtain ⟨m, hm⟩ := hGt.exists_mrf hx hRd
      cases m with
      | init => exact Or.inl hm
      | w w =>
        refine Or.inr ⟨w, ?_, hm⟩
        obtain ⟨-, z, hz, hwz⟩ := hGt.mrf_mem _ _ hm
        rw [hy.loc_eq hz, hX.co_eq z]
        exact List.mem_filter.mpr ⟨(hGt.co_mem z w).mpr ⟨(hGt.mrf_mem _ _ hm).1, hwz⟩,
          by simpa using hst w (Or.inr (Or.inr ⟨hx, hm⟩))⟩
    · exact absurd hW' hW

/-! ### Case 1 -/

/-- Lemma A.14, Case 1, mixed: the next event `e` of `Gs ⊑ Gt` is in `Gt` and its message and
memory sources in `Gt` (if they are events) are in `Gs`. Then a non-revisit step adds `e`, and
the result is `Gt|(Gs.E ∪ {e}) ⊑ Gt`. -/
theorem next_prefix_case1X (hS : SchedSel M P pend next) {c : Config Q} (hp : Pfx M P c.G Gt)
    (hn : next c.G = some e) (he : e ∈ Gt.events)
    (hsrc : ∀ s, Gt.rf e = some (.snd s) → s ∈ c.G.events)
    (hmsrc : ∀ w, Gt.mrf e = some (.w w) → w ∈ c.G.events) :
    ∃ c', StepNRN M next c c' ∧ c'.order = c.order ++ [e] ∧
      c'.G = Gt.restrict (insert e c.G.events) ∧ Pfx M P c'.G Gt := by
  have hst : ∀ a, Gt.porfStep a e → a ∈ c.G.events := fun a ha => by
    rcases porfStep_next hp ((hS.nextEv_of_next hn).2) ha with h | h | h
    · exact h
    · exact hsrc a h
    · exact hmsrc a h
  obtain ⟨c', h1, h2, h3⟩ := hp.stepX_of_next hS he hn hst
  exact ⟨c', h1, h2, h3, h3 ▸ hp.pfx_insert hst⟩

end Sched

/-! ### Case 2: the producer of the next event is outside `Gs` -/

/-- Case 2 for a read: `w₀` is a write of `Gt` to the location of the read `e`. -/
theorem case2_factsW (hp : Pfx M P Gs Gt) {w₀ : Ev Q} (hs : Gt.mrf e = some (.w w₀)) :
    w₀ ∈ Gt.events ∧ w₀.IsWrite ∧ e.IsRead ∧ w₀ ≠ e ∧ ∃ x, e.IsReadOf x ∧ w₀.IsWriteOf x := by
  have hGt := hp.wf'
  obtain ⟨hw, x, hex, hwx⟩ := hGt.mrf_mem _ _ hs
  refine ⟨hw, hwx.isWrite, hex.isRead, fun h => hex.not_isWrite (h ▸ hwx.isWrite), x, hex, hwx⟩

/-- The producer `p₀` (the message or memory source of the next event, outside `Gs`) is the next
event of its thread in `G_p = PrefixExtension(Gs, Gt, p₀)` (Must's `case2_nextEv_s₀`). -/
theorem case2_nextEv_p₀ (hp : Pfx M P Gs Gt) {p₀ : Ev Q} (hp₀ : p₀ ∈ Gt.events)
    (hs₀ : p₀ ∉ Gs.events) : P.nextEv (prefixExt Gs Gt p₀) p₀.tid = some p₀ := by
  have hGt := hp.wf'
  refine nextEv_restrict hGt hp.exec' hp₀ ?_ (fun a ha => ?_) (fun b hb hpo => ?_)
  · rintro h
    rcases Finset.mem_union.mp h with h | h
    · exact hs₀ h
    · exact hGt.porf_irrefl p₀ (mem_pred.mp h).2
  · exact Finset.mem_union_right _ (mem_pred.mpr ⟨ha.1, TransGen.single (Or.inl ha)⟩)
  · rcases Finset.mem_union.mp hb with hb | hb
    · have h := (closed_iff_porf Gt Gs.events).mp hp.closed (TransGen.single (Or.inl hpo))
        (Finset.mem_inter.mpr ⟨hpo.2.1, hb⟩)
      exact hs₀ (Finset.mem_inter.mp h).2
    · exact hGt.porf_irrefl p₀ (TransGen.head (Or.inl hpo) (mem_pred.mp hb).2)

/-- **`case2_unreadX`**: for the read `r₀ = next(Gs)` reading `w₀ ∉ Gs` in `Gt`,
no event of `G_p = PrefixExtension(Gs, Gt, w₀)` reads `w₀` in `Gt`, and `w₀` is unread in
`G_p` and in `G_p + w₀`. Proof: a reader in `Gs` would put `w₀` in `Gs` (closure); a reader
causally before `w₀` closes a cycle `w₀ →mrf q →porf w₀`. -/
theorem case2_unreadX (hp : Pfx M P Gs Gt) {w₀ : Ev Q} (hw₀ : w₀ ∉ Gs.events) :
    (∀ q ∈ (prefixExt Gs Gt w₀).events, Gt.mrf q ≠ some (.w w₀)) ∧
      (∀ q, (prefixExt Gs Gt w₀).mrf q ≠ some (.w w₀)) ∧
      ∀ q, ((prefixExt Gs Gt w₀).add w₀ none none none).mrf q ≠ some (.w w₀) := by
  have hGt := hp.wf'
  have hsub := hp.events_subset
  have h1 : ∀ q ∈ (prefixExt Gs Gt w₀).events, Gt.mrf q ≠ some (.w w₀) := by
    intro q hq hm
    rcases (mem_prefixExt hsub).mp hq with hq | ⟨-, hqw⟩
    · have h := (closed_iff_porf Gt Gs.events).mp hp.closed
        (TransGen.single (Or.inr (Or.inr ⟨hsub hq, hm⟩))) (Finset.mem_inter.mpr ⟨hsub hq, hq⟩)
      exact hw₀ (Finset.mem_inter.mp h).2
    · exact hGt.porf_irrefl w₀ (TransGen.head (Or.inr (Or.inr ⟨(hGt.mem_of_porf hqw).1, hm⟩)) hqw)
  have h2 : ∀ q, (prefixExt Gs Gt w₀).mrf q ≠ some (.w w₀) := by
    intro q hm
    have hq : q ∈ (prefixExt Gs Gt w₀).events := ((hp.prefixExt_right w₀).wf.mrf_some hm).1
    rw [(hp.prefixExt_right w₀).mrf_eq hq] at hm
    exact h1 q hq hm
  refine ⟨h1, h2, fun q hm => ?_⟩
  rw [add_mrf] at hm
  by_cases hq : q = w₀
  · rw [hq, Function.update_self] at hm
    cases hm
  · rw [Function.update_of_ne hq] at hm
    exact h2 q hm

/-- **`case2_readers_outX`** (exclusion only): every reader `q` of `w₀ ∉ Gs` in
`Gt` (in particular every reader other than `r₀`) is neither in `Gs` nor in
`PrefixExtension(Gs, Gt, w₀)`. -/
theorem case2_readers_outX (hp : Pfx M P Gs Gt) {w₀ q : Ev Q} (hw₀ : w₀ ∉ Gs.events)
    (hq : Gt.mrf q = some (.w w₀)) :
    q ∉ Gs.events ∧ q ∉ (prefixExt Gs Gt w₀).events := by
  have h := (case2_unreadX hp hw₀).1
  refine ⟨fun hqs => h q ?_ hq, fun hqp => h q hqp hq⟩
  rw [mem_prefixExt hp.events_subset]
  exact Or.inl hqs

end Mixed.Pf
