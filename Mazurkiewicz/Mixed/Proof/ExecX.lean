import Mazurkiewicz.Mixed.Proof.ExploreX
import Mazurkiewicz.Mixed.Proof.Reflect

/-!
# Mixed M2b (A): executable deciders for the mixed search

Must's executable explorer (`Must/ExploreC.lean`, `Must/AlgCompute.lean`) works on the
proof-level graphs with a supplied consistency decider. This file gives the mixed pieces:

* `consSCB`: a computable SC-consistency test on proof-level graphs (M1's `consFin`
  reflection `consSC_iff_fin`, on the event list of the `Finset`, by `Quotient.liftOn` and
  permutation invariance). `consSCB_iff`: `consSCB G = true ↔ ConsSC G` for graphs with `Supp`
  whose `co` lists only writes of their location (`CoLoc`; every well-formed graph, every
  restriction of one, and every addition to one).
* `porfB` (on configurations, through the insertion order), `prevC`, `delC`, `ctxC`,
  `revisitCfgSC/WC`: computable, equal to `prev`, `del`, `ctx`, `revisitCfgS/W` when the order
  lists the events.
* `tieC T := T.pick consSCB`: the executable ties; equal to `tieOf Model.sc T` on `Supp`,
  `CoLoc` contexts (`tieC_eq`).
* `usableB`, `nextPC`: equal to `Model.sc.nextP` on `Supp`, `CoLoc` graphs.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation

variable {Q : Type} [DecidableEq Q] [Membership Val Q] [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

/-! ### Permutation invariance of the list deciders -/

theorem reachN_perm {α : Type} (r : α → α → Bool) {L L' : List α} (hp : L.Perm L') :
    ∀ n a b, Maz.reachN r L n a b = Maz.reachN r L' n a b := by
  intro n
  induction n with
  | zero => intro a b; rfl
  | succ n ih =>
    intro a b
    simp only [Maz.reachN, ih]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true]
    exact ⟨fun ⟨m, hm, h⟩ => ⟨m, hp.mem_iff.mp hm, h⟩, fun ⟨m, hm, h⟩ => ⟨m, hp.mem_iff.mpr hm, h⟩⟩

theorem acyclicBF_perm {α : Type} [DecidableEq α] (r : α → α → Bool) {L L' : List α}
    (hp : L.Perm L') : Condpor.Targets.acyclicBF r L = Condpor.Targets.acyclicBF r L' := by
  rw [Condpor.Targets.acyclicBF_eq, Condpor.Targets.acyclicBF_eq]
  unfold Maz.acyclicB
  rw [hp.length_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, reachN_perm r hp]
  exact ⟨fun h a ha => h a (hp.mem_iff.mpr ha), fun h a ha => h a (hp.mem_iff.mp ha)⟩

/-! ### The consistency test -/

namespace Graph

/-- The locations written by the events of `L`. -/
def wLocs (L : List (Ev Q)) : List Loc :=
  L.filterMap (fun e => if e.IsWrite then e.lab.loc? else none)

theorem mem_wLocs {L : List (Ev Q)} {x : Loc} : x ∈ wLocs L ↔ ∃ e ∈ L, e.IsWriteOf x := by
  unfold wLocs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    split_ifs at h with hw
    exact ⟨e, he, Ev.isWriteOf_iff.mpr ⟨hw, h⟩⟩
  · rintro ⟨e, he, h⟩
    obtain ⟨hw, hl⟩ := Ev.isWriteOf_iff.mp h
    exact ⟨e, he, by rw [if_pos hw]; exact hl⟩

/-- M1's finite SC test on the event list `L`. -/
def consFinB (G : Graph Q) (L : List (Ev Q)) : Bool :=
  decide (G.WfFin L (wLocs L)) &&
    Condpor.Targets.acyclicBF (fun a b => decide (G.HbFin (wLocs L) a b)) L

theorem consFinB_perm (G : Graph Q) {L L' : List (Ev Q)} (hp : L.Perm L') :
    G.consFinB L = G.consFinB L' := by
  have hm : ∀ e, e ∈ L ↔ e ∈ L' := fun e => hp.mem_iff
  have hl : ∀ x, x ∈ wLocs L ↔ x ∈ wLocs L' := fun x => by simp only [mem_wLocs, hm]
  have hhb : (fun a b => decide (G.HbFin (wLocs L) a b)) =
      (fun a b => decide (G.HbFin (wLocs L') a b)) := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, HbFin, hl]
  unfold consFinB
  rw [hhb, acyclicBF_perm _ hp]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, WfFin, List.mem_append, hm, hl, acyclicBF_perm _ hp]

/-- **The executable SC test** on a proof-level graph. -/
def consSCB (G : Graph Q) : Bool :=
  Quotient.liftOn G.events.val (fun L => G.consFinB L) (fun _ _ hp => G.consFinB_perm hp)

/-- `co` lists only writes of its location. -/
def CoLoc (G : Graph Q) : Prop := ∀ x, ∀ y ∈ G.co x, y.IsWriteOf x

theorem Wf.coLoc {G : Graph Q} (hG : G.Wf) : G.CoLoc := fun x y hy =>
  ((hG.co_mem x y).mp hy).2

theorem CoLoc.restrict {G : Graph Q} (h : G.CoLoc) (E : Finset (Ev Q)) : (G.restrict E).CoLoc :=
  fun x y hy => h x y (List.mem_of_mem_filter hy)

theorem CoLoc.remove {G : Graph Q} (h : G.CoLoc) (E : Finset (Ev Q)) : (G.remove E).CoLoc :=
  h.restrict _

theorem CoLoc.add {G : Graph Q} (h : G.CoLoc) (e : Ev Q) src msrc out :
    (G.add e src msrc out).CoLoc := by
  intro x y hy
  rw [add_co] at hy
  split_ifs at hy with hx
  · rcases List.mem_append.mp hy with hy | hy
    · exact h x y hy
    · rw [List.mem_singleton.mp hy]; exact hx
  · exact h x y hy

theorem consSCB_eq {G : Graph Q} {L : List (Ev Q)} (hL : (L : Multiset (Ev Q)) = G.events.val) :
    G.consSCB = G.consFinB L := by
  unfold consSCB
  rw [← hL]
  rfl

/-- **`consSCB` decides `ConsSC`** on `Supp`, `CoLoc` graphs. -/
theorem consSCB_iff {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) :
    G.consSCB = true ↔ Model.ConsSC G := by
  obtain ⟨L, hL⟩ := Quotient.exists_rep G.events.val
  have hL' : (L : Multiset (Ev Q)) = G.events.val := hL
  have hm : ∀ e, e ∈ G.events ↔ e ∈ L := fun e => by
    rw [← Finset.mem_val, ← hL', Multiset.mem_coe]
  have hP : G.Pres L (wLocs L) := by
    refine ⟨hm, fun e he => hS.1 e (fun h => he ((hm e).mp h)), fun x hx => ?_⟩
    rcases hco : G.co x with _ | ⟨y, l⟩
    · rfl
    · exfalso
      have hy : y ∈ G.co x := by rw [hco]; exact List.mem_cons_self
      exact hx (mem_wLocs.mpr ⟨y, (hm y).mp (hS.2 x y hy), hC x y hy⟩)
  rw [consSCB_eq hL', consSC_iff_fin hP, consFinB, Bool.and_eq_true, decide_eq_true_iff]

end Graph

/-! ### Causality on configurations, `prev`, `del`, `ctx`, revisits -/

namespace Config

/-- `porf` decided through the insertion order. -/
def porfB (c : Config Q) (a b : Ev Q) : Bool :=
  Maz.reachN (fun x y => decide (c.G.porfStep x y)) c.order c.order.length a b

/-- The order lists the events. -/
def Lists (c : Config Q) : Prop := ∀ e, e ∈ c.order ↔ e ∈ c.G.events

theorem porfB_iff {c : Config Q} (hm : c.Lists) {a b : Ev Q} :
    c.porfB a b = true ↔ c.G.porf a b := by
  unfold porfB
  rw [Maz.reachN_iff _ _ (fun x y h => (hm y).mpr (Graph.porfStep_target (of_decide_eq_true h)))]
  have : (fun x y => decide (c.G.porfStep x y) = true) = c.G.porfStep := by
    funext x y; exact propext decide_eq_true_iff
  rw [this]
  rfl

/-- `prev`, computable. -/
def prevC (H : Config Q) (d e : Ev Q) : Finset (Ev Q) :=
  H.G.events.filter (fun q => decide (H.pos q ≤ H.pos d) || H.porfB q e)

/-- `del`, computable. -/
def delC (H : Config Q) (r e : Ev Q) : Finset (Ev Q) :=
  H.G.events.filter (fun d => decide (d ≠ e ∧ H.pos r < H.pos d) && !H.porfB d e)

/-- `ctx`, computable. -/
def ctxC (H : Config Q) (d e : Ev Q) : Graph Q := (H.G.restrict (H.prevC d e)).remove {d}

theorem prevC_eq {H : Config Q} (hm : H.Lists) (d e : Ev Q) : H.prevC d e = H.prev d e := by
  ext q
  rw [mem_prev]
  simp only [prevC, Finset.mem_filter, Bool.or_eq_true, decide_eq_true_eq, porfB_iff hm]

theorem delC_eq {H : Config Q} (hm : H.Lists) (r e : Ev Q) : H.delC r e = H.del r e := by
  ext d
  rw [mem_del]
  simp only [delC, Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, porfB_iff hm]
  tauto

theorem ctxC_eq {H : Config Q} (hm : H.Lists) (d e : Ev Q) : H.ctxC d e = H.ctx d e := by
  rw [ctxC, prevC_eq hm]
  rfl

/-- The send revisit successor, computable. -/
def revisitCfgSC (H : Config Q) (r s : Ev Q) : Config Q :=
  ⟨(H.G.remove (H.delC r s)).setRF r (.snd s),
    H.order.filter (fun d => decide (d ∉ H.delC r s ∧ d ≠ s)) ++ [s]⟩

/-- The write revisit successor, computable. -/
def revisitCfgWC (H : Config Q) (r w : Ev Q) (wp : MSrc Q) : Config Q :=
  ⟨((H.G.remove (insert w (H.delC r w))).addAt w wp).setMRF r (.w w),
    H.order.filter (fun d => decide (d ∉ H.delC r w ∧ d ≠ w)) ++ [w]⟩

theorem revisitCfgSC_eq {H : Config Q} (hm : H.Lists) (r s : Ev Q) :
    H.revisitCfgSC r s = H.revisitCfgS r s := by
  simp only [revisitCfgSC, revisitCfgS, delC_eq hm]

theorem revisitCfgWC_eq {H : Config Q} (hm : H.Lists) (r w : Ev Q) (wp : MSrc Q) :
    H.revisitCfgWC r w wp = H.revisitCfgW r w wp := by
  simp only [revisitCfgWC, revisitCfgW, delC_eq hm]

theorem Inv.lists {M : Model Q} {P : Program Q} {c : Config Q} (h : c.Inv M P) : c.Lists := h.mem

theorem Lists.add {c : Config Q} (h : c.Lists) (e : Ev Q) src msrc out :
    (c.add e src msrc out).Lists := by
  intro x
  simp only [Config.add, List.mem_append, List.mem_singleton, Graph.add_events,
    Finset.mem_insert, h x]
  tauto

end Config

/-! ### Ties -/

/-- The executable tie of a selection. -/
def tieC (T : Sel Q) : Tie Q := T.pick Graph.consSCB

theorem tieC_eq (T : Sel Q) {X : Graph Q} (hS : X.Supp) (hC : X.CoLoc) (e : Ev Q) :
    tieC T X e = tieOf Model.sc T X e := by
  unfold tieC tieOf Sel.pick Graph.cands
  congr 3
  apply Finset.filter_congr
  intro s _
  rw [Graph.consSCB_iff (hS.add _ _ _ _) (hC.add _ _ _ _), consC_iff]
  exact Iff.rfl

/-! ### The scheduler -/

/-- Usable (`Model.sc`), executable. -/
def usableB (G : Graph Q) (e : Ev Q) : Bool :=
  !decide e.IsRecvB || decide (∃ s ∈ G.S, (G.add e (some (.snd s)) none none).consSCB = true)

/-- `availM`, executable. -/
def availC (P : Program Q) (G : Graph Q) : List (Ev Q) :=
  P.threads.filterMap fun t => (P.nextEv G t).filter (usableB G)

/-- `nextP`, executable. -/
def nextPC (P : Program Q) (G : Graph Q) : Option (Ev Q) := (availC P G).head?

theorem usableB_iff {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) (e : Ev Q) :
    usableB G e = true ↔ Model.sc.Usable G e := by
  unfold usableB Model.Usable
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (Graph.consSCB_iff (hS.add _ _ _ _) (hC.add _ _ _ _)).mp h⟩
  · rintro (h | ⟨s, hs, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, (Graph.consSCB_iff (hS.add _ _ _ _) (hC.add _ _ _ _)).mpr h⟩

theorem availC_eq (P : Program Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) :
    availC P G = Model.sc.availM P G := by
  unfold availC Model.availM
  apply List.filterMap_congr
  intro t _
  congr 1
  funext e
  rw [Bool.eq_iff_iff, usableB_iff hS hC, @decide_eq_true_iff _ (Classical.propDecidable _)]

theorem nextPC_eq (P : Program Q) {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) :
    nextPC P G = Model.sc.nextP P G := by
  unfold nextPC Model.nextP
  rw [availC_eq P hS hC]

end Mixed.Pf

#print axioms Mixed.Pf.Graph.consSCB_iff
#print axioms Mixed.Pf.Config.porfB_iff
#print axioms Mixed.Pf.Config.revisitCfgWC_eq
#print axioms Mixed.Pf.tieC_eq
#print axioms Mixed.Pf.nextPC_eq
