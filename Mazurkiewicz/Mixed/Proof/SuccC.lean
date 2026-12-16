import Mazurkiewicz.Mixed.Proof.ExecX

/-!
# Mixed: the executable successor function and `exploreXC_spec`

Must's `stepM` / `mem_stepM_iff` / `stepM_spec` (`Must/ExploreC.lean`, `Must/AlgCompute.lean`,
`Must/Branch.lean`) for the mixed search, with the deciders of `ExecX.lean`:

* `RevCondC`, `RevGuardC`, `NrAddC`, `BranchStepC`: the conditions of `StepX` with bounded
  quantifiers, `consSCB`, `porfB`, `prevC`, `delC`, `ctxC` and the executable tie `tieC T`;
  decidable; equal to `RevCond`, `RevGuard`, `NrAdd`, `BranchStep` (with `Model.sc` and
  `tieOf Model.sc T`) on configurations with `Inv` (`revCondC_iff`, `revGuardC_iff`,
  `branchStepC_iff`).
* `branchesC c e`: the candidate branches, in the reference explorer's order (sources: sends in
  insertion order, then `⊥`; memory sources: `init`, then `co`; outcomes increasing; write
  positions: `init`, then `co`; revisitees in insertion order). `succC T P`: filter by
  `BranchStepC`, map by `applyC`.
* `NrAddB`, `BranchStepB`, `succB`: the same over a consistency test, a tie and a scheduler;
  `NrAddC`, `BranchStepC`, `succC` are their instances for `Model.sc`.
* `revCondB_iff`, `revGuardB_iff`, `nrAddB_iff`, `branchStepB_iff`, `mem_branchesN`,
  `succB_spec_inv`: the same correspondence for every `ModelX` with a scheduler, a consistency test
  deciding its consistency and a tie agreeing with the proof-level tie on supported, `co`-located
  graphs; the `Model.sc` statements are their instances.
* `succC_spec`: `SuccSpec Model.sc (tieOf Model.sc T) P (succC T P)`.
* `exploreXC T P fuel := exploreX (succC T P) fuel` (executable); **`exploreXC_spec`**.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false
set_option linter.unusedDecidableInType false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q] [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

deriving instance DecidableEq for Branch

instance (G : Graph Q) (x : Loc) : DecidablePred (ValidPos G x) := fun wp => by
  cases wp <;> unfold ValidPos <;> infer_instance

/-! ### Support of the successor graphs -/

namespace Graph

theorem mem_placeAfter {l : List (Ev Q)} {e y : Ev Q} {wp : MSrc Q} :
    y ∈ placeAfter l e wp ↔ y = e ∨ y ∈ l := by
  cases wp <;> simp [placeAfter]

theorem Supp.setRF {G : Graph Q} (hG : G.Supp) {r : Ev Q} (hr : r ∈ G.events) (x : Src Q) :
    (G.setRF r x).Supp := by
  refine ⟨fun y hy => ?_, hG.2⟩
  have hyr : y ≠ r := fun h => hy (h ▸ hr)
  show Function.update G.rf r (some x) y = none ∧ G.mrf y = none ∧ G.nd y = none
  rw [Function.update_of_ne hyr]
  exact hG.1 y hy

theorem Supp.setMRF {G : Graph Q} (hG : G.Supp) {r : Ev Q} (hr : r ∈ G.events) (m : MSrc Q) :
    (G.setMRF r m).Supp := by
  refine ⟨fun y hy => ?_, hG.2⟩
  have hyr : y ≠ r := fun h => hy (h ▸ hr)
  show G.rf y = none ∧ Function.update G.mrf r (some m) y = none ∧ G.nd y = none
  rw [Function.update_of_ne hyr]
  exact hG.1 y hy

theorem Supp.addAt {G : Graph Q} (hG : G.Supp) (e : Ev Q) (wp : MSrc Q) : (G.addAt e wp).Supp := by
  refine ⟨fun y hy => ?_, fun x y hy => ?_⟩
  · simp only [Graph.addAt, Finset.mem_insert, not_or] at hy ⊢
    simp only [Function.update_of_ne hy.1]
    exact hG.1 y hy.2
  · simp only [Graph.addAt, Finset.mem_insert] at hy ⊢
    split_ifs at hy
    · rcases mem_placeAfter.mp hy with h | h
      · exact Or.inl h
      · exact Or.inr (hG.2 x y h)
    · exact Or.inr (hG.2 x y hy)

theorem CoLoc.addAt {G : Graph Q} (hC : G.CoLoc) (e : Ev Q) (wp : MSrc Q) : (G.addAt e wp).CoLoc := by
  intro x y hy
  simp only [Graph.addAt] at hy
  split_ifs at hy with hx
  · rcases mem_placeAfter.mp hy with h | h
    · rw [h]; exact hx
    · exact hC x y h
  · exact hC x y hy

theorem CoLoc.setRF {G : Graph Q} (hC : G.CoLoc) (r : Ev Q) (x : Src Q) : (G.setRF r x).CoLoc := hC
theorem CoLoc.setMRF {G : Graph Q} (hC : G.CoLoc) (r : Ev Q) (m : MSrc Q) :
    (G.setMRF r m).CoLoc := hC

end Graph

/-! ### The revisit condition and guard -/

/-- `RevCond` with bounded quantifiers and the computable `prevC`, `ctxC`. -/
def RevCondC (tie : Tie Q) (H : Config Q) (d e : Ev Q) : Prop :=
  if d.IsRecvNB then H.G.rf d = some .bot
  else if d.IsND then H.G.nd d = Must.minVal d.ndSet
  else if d.IsRecvB then
    ∃ s' ∈ (sndOf (H.G.rf d)).toList, tie (H.ctxC d e) d = some (s'.tid, s'.idx)
  else if d.IsRead then
    ∃ x ∈ d.lab.loc?.toList, d.IsReadOf x ∧ H.G.mrf d = some ((H.ctxC d e).maxWrite x)
  else if d.IsWrite then
    (∀ q ∈ H.prevC d e, H.G.mrf q ≠ some (.w d)) ∧
      ∀ x ∈ d.lab.loc?.toList, d.IsWriteOf x → ∀ y ∈ H.G.co x, y ∈ H.prevC d e →
        y = d ∨ (H.G.co x).Before y d
  else ∀ q ∈ H.prevC d e, q.IsRecv → H.G.rf q ≠ some (.snd d)

instance (tie : Tie Q) (H : Config Q) (d e : Ev Q) : Decidable (RevCondC tie H d e) := by
  unfold RevCondC; infer_instance

/-- Supported, `co`-located graph with its order listing the events. -/
structure Config.Good (H : Config Q) : Prop where
  lists : H.Lists
  supp : H.G.Supp
  coLoc : H.G.CoLoc

theorem Config.Inv.good {M : Model Q} {P : Program Q} {c : Config Q} (h : c.Inv M P) : c.Good :=
  ⟨h.mem, h.wf.supp, h.wf.coLoc⟩

theorem Config.Good.add {c : Config Q} (h : c.Good) (e : Ev Q) src msrc out :
    (c.add e src msrc out).Good :=
  ⟨h.lists.add e src msrc out, h.supp.add e src msrc out, h.coLoc.add e src msrc out⟩

/-- `RevCondC` with a tie `tieB` decides `RevCond` with a tie `tie` that agrees with `tieB` on
supported, `co`-located graphs (the contexts of the condition are such graphs). -/
theorem revCondB_iff {tieB tie : Tie Q}
    (htie : ∀ X : Graph Q, X.Supp → X.CoLoc → ∀ e, tieB X e = tie X e) {H : Config Q}
    (hH : H.Good) (d e : Ev Q) : RevCondC tieB H d e ↔ RevCond tie H d e := by
  have htie : tieB (H.ctx d e) d = tie (H.ctx d e) d :=
    htie _ ((hH.supp.restrict _).restrict _) ((hH.coLoc.restrict _).remove _) d
  unfold RevCondC RevCond
  rw [ctxC_eq hH.lists, prevC_eq hH.lists, htie]
  split_ifs
  · exact Iff.rfl
  · exact Iff.rfl
  · constructor
    · rintro ⟨s', hs, h⟩; exact ⟨s', mem_sndOf.mp hs, h⟩
    · rintro ⟨s', hs, h⟩; exact ⟨s', mem_sndOf.mpr hs, h⟩
  · constructor
    · rintro ⟨x, -, h⟩; exact ⟨x, h⟩
    · rintro ⟨x, h⟩; exact ⟨x, by simp [(Ev.isReadOf_iff.mp h.1).2], h⟩
  · refine and_congr_right fun _ => ⟨fun h x hx => h x ?_ hx, fun h x _ hx => h x hx⟩
    simp [(Ev.isWriteOf_iff.mp hx).2]
  · exact Iff.rfl

theorem revCondC_iff (T : Sel Q) {H : Config Q} (hH : H.Good) (d e : Ev Q) :
    RevCondC (tieC T) H d e ↔ RevCond (tieOf Model.sc T) H d e :=
  revCondB_iff (fun _ hS hC e => tieC_eq T hS hC e) hH d e

/-- `RevGuard` with bounded quantifiers and the computable `porfB`, `delC`. -/
def RevGuardC (tie : Tie Q) (H : Config Q) (r e : Ev Q) : Prop :=
  r ∈ H.G.events ∧ ((r.IsRecv ∧ e.Matches r) ∨ ∃ x ∈ r.lab.loc?.toList, r.IsReadOf x ∧ e.IsWriteOf x) ∧
    H.porfB r e = false ∧ (∀ d ∈ insert r (H.delC r e), RevCondC tie H d e) ∧ RevCondC tie H e e

instance (tie : Tie Q) (H : Config Q) (r e : Ev Q) : Decidable (RevGuardC tie H r e) := by
  unfold RevGuardC; infer_instance

/-- `RevGuardC` with `tieB` decides `RevGuard` with `tie` (as `revCondB_iff`). -/
theorem revGuardB_iff {tieB tie : Tie Q}
    (htie : ∀ X : Graph Q, X.Supp → X.CoLoc → ∀ e, tieB X e = tie X e) {H : Config Q}
    (hH : H.Good) (r e : Ev Q) : RevGuardC tieB H r e ↔ RevGuard tie H r e := by
  have hp : H.porfB r e = false ↔ ¬ H.G.porf r e := by
    rw [← porfB_iff hH.lists, Bool.not_eq_true]
  have ht : ((r.IsRecv ∧ e.Matches r) ∨ ∃ x ∈ r.lab.loc?.toList, r.IsReadOf x ∧ e.IsWriteOf x) ↔
      ((r.IsRecv ∧ e.Matches r) ∨ ∃ x, r.IsReadOf x ∧ e.IsWriteOf x) := by
    refine or_congr Iff.rfl ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, ?_, h⟩⟩
    simp [(Ev.isReadOf_iff.mp h.1).2]
  unfold RevGuardC
  rw [ht, hp, delC_eq hH.lists]
  simp only [revCondB_iff htie hH]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩

theorem revGuardC_iff (T : Sel Q) {H : Config Q} (hH : H.Good) (r e : Ev Q) :
    RevGuardC (tieC T) H r e ↔ RevGuard (tieOf Model.sc T) H r e :=
  revGuardB_iff (fun _ hS hC e => tieC_eq T hS hC e) hH r e

/-! ### Non-revisit additions -/

/-- The disjunction of `NrAdd` with bounded quantifiers and the consistency test `consB`
(without the scheduler clause). -/
def NrAddB (consB : Graph Q → Bool) (G : Graph Q) (e : Ev Q) (src : Option (Src Q))
    (msrc : Option (MSrc Q)) (out : Option Val) : Prop :=
  (∃ v ∈ out.toList, e.IsND ∧ v ∈ e.ndSet ∧ src = none ∧ msrc = none) ∨
    (e.IsRecv ∧ msrc = none ∧ out = none ∧ (src = some .bot ∨ ∃ s ∈ G.S, src = some (.snd s)) ∧
      consB (G.add e src msrc out) = true) ∨
    (∃ x ∈ e.lab.loc?.toList, e.IsReadOf x ∧ src = none ∧ out = none ∧
      (msrc = some .init ∨ ∃ w ∈ G.co x, msrc = some (.w w)) ∧ consB (G.add e src msrc out) = true) ∨
    (e.IsSend ∧ src = none ∧ msrc = none ∧ out = none ∧ consB (G.add e src msrc out) = true) ∨
    (e.IsLoc ∧ src = none ∧ msrc = none ∧ out = none)

instance (consB : Graph Q → Bool) (G : Graph Q) (e : Ev Q) src msrc out :
    Decidable (NrAddB consB G e src msrc out) := by
  unfold NrAddB; infer_instance

/-- The disjunction of `NrAdd` with bounded quantifiers and `consSCB` (without `nextP`). -/
def NrAddC (G : Graph Q) (e : Ev Q) (src : Option (Src Q)) (msrc : Option (MSrc Q))
    (out : Option Val) : Prop :=
  NrAddB Graph.consSCB G e src msrc out

instance (G : Graph Q) (e : Ev Q) src msrc out : Decidable (NrAddC G e src msrc out) := by
  unfold NrAddC; infer_instance

/-- `NrAddB` with a test `consB` that decides `N.cons` on supported, `co`-located graphs decides
`NrAddN` for the scheduler `sch`. -/
theorem nrAddB_iff {N : ModelX Q} {consB : Graph Q → Bool}
    (hcons : ∀ G : Graph Q, G.Supp → G.CoLoc → (consB G = true ↔ N.cons G))
    {sch : Graph Q → Option (Ev Q)} {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) {e : Ev Q}
    (hn : sch G = some e) (src : Option (Src Q)) (msrc : Option (MSrc Q))
    (out : Option Val) : NrAddB consB G e src msrc out ↔ NrAddN N sch G e src msrc out := by
  have hk := hcons _ (hS.add e src msrc out) (hC.add e src msrc out)
  unfold NrAddB NrAddN
  rw [hk, and_iff_right hn]
  refine or_congr ?_ (or_congr Iff.rfl (or_congr ?_ Iff.rfl))
  · constructor
    · rintro ⟨v, hv, h1, h2, h3, h4⟩
      exact ⟨v, h1, h2, h3, h4, by simpa using hv⟩
    · rintro ⟨v, h1, h2, h3, h4, rfl⟩
      exact ⟨v, by simp, h1, h2, h3, h4⟩
  · constructor
    · rintro ⟨x, -, h⟩; exact ⟨x, h⟩
    · rintro ⟨x, h⟩; exact ⟨x, by simp [(Ev.isReadOf_iff.mp h.1).2], h⟩

theorem nrAddC_iff {P : Program Q} {G : Graph Q} (hS : G.Supp) (hC : G.CoLoc) {e : Ev Q}
    (hn : Model.sc.nextP P G = some e) (src : Option (Src Q)) (msrc : Option (MSrc Q))
    (out : Option Val) : NrAddC G e src msrc out ↔ NrAdd Model.sc P G e src msrc out :=
  nrAddB_iff (N := (Model.sc : Model Q).toModelX) (fun _ hS hC => Graph.consSCB_iff hS hC) hS hC hn
    src msrc out

/-! ### Branches -/

/-- The successor of a branch, computable (`Branch.apply`). -/
def applyC (c : Config Q) : Branch Q → Config Q
  | .nr e src msrc out => c.add e src msrc out
  | .nrW e wp => c.addAt e wp
  | .revS e r => (c.add e none none none).revisitCfgSC r e
  | .revW e r wp => (c.add e none none none).revisitCfgWC r e wp

theorem applyC_eq {c : Config Q} (hm : c.Lists) (b : Branch Q) : applyC c b = b.apply c := by
  rcases b with ⟨e, s, m, o⟩ | ⟨e, wp⟩ | ⟨e, r⟩ | ⟨e, r, wp⟩
  · rfl
  · rfl
  · exact revisitCfgSC_eq (hm.add _ _ _ _) r e
  · exact revisitCfgWC_eq (hm.add _ _ _ _) r e wp

/-- `BranchStep` to `applyC`, without the scheduler clause, with the consistency test `consB`
and the tie `tie`. -/
def BranchStepB (consB : Graph Q → Bool) (tie : Tie Q) (c : Config Q) : Branch Q → Prop
  | .nr e src msrc out => NrAddB consB c.G e src msrc out
  | .nrW e wp => ∃ x ∈ e.lab.loc?.toList, e.IsWriteOf x ∧ ValidPos c.G x wp ∧
      consB (c.G.addAt e wp) = true
  | .revS e r => e.IsSend ∧ RevGuardC tie (c.add e none none none) r e ∧
      consB ((c.add e none none none).revisitCfgSC r e).G = true
  | .revW e r wp => ∃ x ∈ e.lab.loc?.toList, e.IsWriteOf x ∧
      RevGuardC tie (c.add e none none none) r e ∧
      ValidPos ((c.add e none none none).G.remove (insert e ((c.add e none none none).delC r e)))
        x wp ∧
      consB ((c.add e none none none).revisitCfgWC r e wp).G = true

instance (consB : Graph Q → Bool) (tie : Tie Q) (c : Config Q) (b : Branch Q) :
    Decidable (BranchStepB consB tie c b) := by
  cases b <;> unfold BranchStepB <;> infer_instance

/-- `BranchStep` to `applyC`, without the `nextP` clause, with the executable deciders. -/
def BranchStepC (T : Sel Q) (c : Config Q) (b : Branch Q) : Prop :=
  BranchStepB Graph.consSCB (tieC T) c b

instance (T : Sel Q) (c : Config Q) (b : Branch Q) : Decidable (BranchStepC T c b) := by
  unfold BranchStepC; infer_instance

theorem not_mem_del_self {H : Config Q} {r e : Ev Q} : r ∉ H.del r e := fun h =>
  lt_irrefl _ (mem_del.mp h).2.2.1

/-- The consistency test of a send revisit successor. -/
theorem consS_iffB {N : ModelX Q} {consB : Graph Q → Bool}
    (hcons : ∀ G : Graph Q, G.Supp → G.CoLoc → (consB G = true ↔ N.cons G)) {H : Config Q}
    (hH : H.Good) {r e : Ev Q} (hr : r ∈ H.G.events) :
    consB (H.revisitCfgSC r e).G = true ↔ N.cons (H.revisitCfgS r e).G := by
  rw [revisitCfgSC_eq hH.lists]
  have hr' : r ∈ (H.G.remove (H.del r e)).events := by
    simp only [Graph.remove, restrict_events, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨hr, hr, not_mem_del_self⟩
  exact hcons _ ((hH.supp.restrict _).setRF hr' _) ((hH.coLoc.remove _).setRF _ _)

theorem consS_iff {H : Config Q} (hH : H.Good) {r e : Ev Q} (hr : r ∈ H.G.events) :
    (H.revisitCfgSC r e).G.consSCB = true ↔ Model.sc.cons (H.revisitCfgS r e).G :=
  consS_iffB (N := (Model.sc : Model Q).toModelX) (fun _ hS hC => Graph.consSCB_iff hS hC) hH hr

/-- The consistency test of a write revisit successor. -/
theorem consW_iffB {N : ModelX Q} {consB : Graph Q → Bool}
    (hcons : ∀ G : Graph Q, G.Supp → G.CoLoc → (consB G = true ↔ N.cons G)) {H : Config Q}
    (hH : H.Good) {r e : Ev Q} (hr : r ∈ H.G.events) (hre : r ≠ e) (wp : MSrc Q) :
    consB (H.revisitCfgWC r e wp).G = true ↔ N.cons (H.revisitCfgW r e wp).G := by
  rw [revisitCfgWC_eq hH.lists]
  have hr' : r ∈ ((H.G.remove (insert e (H.del r e))).addAt e wp).events := by
    simp only [Graph.addAt, Graph.remove, restrict_events, Finset.mem_insert, Finset.mem_inter,
      Finset.mem_sdiff]
    exact Or.inr ⟨hr, hr, fun h => h.elim hre not_mem_del_self⟩
  exact hcons _ (((hH.supp.restrict _).addAt _ _).setMRF hr' _)
    (((hH.coLoc.remove _).addAt _ _).setMRF _ _)

theorem consW_iff {H : Config Q} (hH : H.Good) {r e : Ev Q} (hr : r ∈ H.G.events) (hre : r ≠ e)
    (wp : MSrc Q) :
    (H.revisitCfgWC r e wp).G.consSCB = true ↔ Model.sc.cons (H.revisitCfgW r e wp).G :=
  consW_iffB (N := (Model.sc : Model Q).toModelX) (fun _ hS hC => Graph.consSCB_iff hS hC) hH hr
    hre wp

theorem revGuard_ne {tie : Tie Q} {H : Config Q} {r e : Ev Q} (hg : RevGuard tie H r e) : r ≠ e := by
  rintro rfl
  rcases hg.target with ⟨hR, hm⟩ | ⟨x, hx, hw⟩
  · exact (Ev.Matches.isSend hm).not_isRecv hR
  · exact hx.not_isWrite hw.isWrite

/-- **`BranchStepB` decides `BranchStepN`**, for a consistency test that decides `N.cons` and a
tie that agrees with `tie` on supported, `co`-located graphs, for the branches of the next event
of a configuration that is `Good`. -/
theorem branchStepB_iff {N : ModelX Q} {consB : Graph Q → Bool}
    (hcons : ∀ G : Graph Q, G.Supp → G.CoLoc → (consB G = true ↔ N.cons G)) {tieB tie : Tie Q}
    (htie : ∀ X : Graph Q, X.Supp → X.CoLoc → ∀ e, tieB X e = tie X e)
    {sch : Graph Q → Option (Ev Q)} {c : Config Q} (hg : c.Good) {b : Branch Q}
    (hn : sch c.G = some b.ev) :
    BranchStepB consB tieB c b ↔ BranchStepN N tie sch c b (b.apply c) := by
  have hH : (c.add b.ev none none none).Good := hg.add _ _ _ _
  rcases b with ⟨e, s, m, o⟩ | ⟨e, wp⟩ | ⟨e, r⟩ | ⟨e, r, wp⟩ <;> simp only [Branch.ev] at hn hH
  · simp only [BranchStepB, BranchStepN, Branch.apply, and_true]
    exact nrAddB_iff hcons hg.supp hg.coLoc hn s m o
  · have hk := hcons _ (hg.supp.addAt e wp) (hg.coLoc.addAt e wp)
    simp only [BranchStepB, BranchStepN, Branch.apply, and_true]
    constructor
    · rintro ⟨x, -, h1, h2, h3⟩; exact ⟨x, hn, h1, h2, hk.mp h3⟩
    · rintro ⟨x, -, h1, h2, h3⟩
      exact ⟨x, by simp [(Ev.isWriteOf_iff.mp h1).2], h1, h2, hk.mpr h3⟩
  · simp only [BranchStepB, BranchStepN, Branch.apply, and_true]
    rw [revGuardB_iff htie hH]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨hn, h1, h2, (consS_iffB hcons hH h2.mem).mp h3⟩
    · rintro ⟨-, h1, h2, h3⟩; exact ⟨h1, h2, (consS_iffB hcons hH h2.mem).mpr h3⟩
  · simp only [BranchStepB, BranchStepN, Branch.apply, and_true]
    rw [revGuardB_iff htie hH, delC_eq hH.lists]
    constructor
    · rintro ⟨x, -, h1, h2, h3, h4⟩
      exact ⟨x, hn, h1, h2, h3, (consW_iffB hcons hH h2.mem (revGuard_ne h2) wp).mp h4⟩
    · rintro ⟨x, -, h1, h2, h3, h4⟩
      exact ⟨x, by simp [(Ev.isWriteOf_iff.mp h1).2], h1, h2, h3,
        (consW_iffB hcons hH h2.mem (revGuard_ne h2) wp).mpr h4⟩

/-- **`BranchStepC` decides `BranchStep`** (Must's `mem_revisitsOf_iff`, `mem_stepM_iff`), for
the branches of the next event of a configuration with `Inv`. -/
theorem branchStepC_iff (T : Sel Q) {P : Program Q} {c : Config Q} (hc : c.Inv Model.sc P)
    {b : Branch Q} (hn : Model.sc.nextP P c.G = some b.ev) :
    BranchStepC T c b ↔ BranchStep Model.sc (tieOf Model.sc T) P c b (b.apply c) :=
  (branchStepB_iff (N := (Model.sc : Model Q).toModelX) (tie := tieOf Model.sc T)
    (fun _ hS hC => Graph.consSCB_iff hS hC) (fun _ hS hC e => tieC_eq T hS hC e) hc.good
    hn).trans branchStep_iff_N.symm

/-- The `co` list of the location of `e` (empty for a non-memory event). -/
def coOf (G : Graph Q) (e : Ev Q) : List (Ev Q) :=
  match e.lab.loc? with
  | some x => G.co x
  | none => []

/-- The candidate branches at `c` for the next event `e`, in the reference explorer's order. -/
def branchesC (c : Config Q) (e : Ev Q) : List (Branch Q) :=
  let H := c.add e none none none
  let srcs : List (Option (Src Q)) :=
    none :: (c.order.filter (fun s => decide s.IsSend)).map (fun s => some (.snd s)) ++ [some .bot]
  let msrcs : List (Option (MSrc Q)) := none :: some .init :: (coOf c.G e).map (fun w => some (.w w))
  let outs : List (Option Val) := none :: (Must.ndList e.ndSet).map some
  let wps : List (MSrc Q) := .init :: (coOf c.G e).map .w
  let wpsH : List (MSrc Q) := .init :: (coOf H.G e).map .w
  (srcs.flatMap fun s => msrcs.flatMap fun m => outs.map fun o => Branch.nr e s m o) ++
    wps.map (Branch.nrW e) ++ H.order.map (Branch.revS e) ++
    H.order.flatMap (fun r => wpsH.map (Branch.revW e r))

theorem ev_of_mem_branchesC {c : Config Q} {e : Ev Q} {b : Branch Q} (h : b ∈ branchesC c e) :
    b.ev = e := by
  simp only [branchesC, List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with ((⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩ <;> rfl

theorem coOf_eq {G : Graph Q} {e : Ev Q} {x : Loc} (h : e.lab.loc? = some x) : coOf G e = G.co x := by
  simp [coOf, h]

/-- Every enabled branch of a search with a scheduler is a candidate (`mem_cands`, executable
form). -/
theorem mem_branchesN {N : ModelX Q} {P : Program Q} {tie : Tie Q}
    {sch : Graph Q → Option (Ev Q)} {c d : Config Q} {b : Branch Q} (hc : c.InvE N P)
    (h : BranchStepN N tie sch c b d) : b ∈ branchesC c b.ev := by
  have hm : c.Lists := hc.mem
  rcases b with ⟨e, s, m, o⟩ | ⟨e, wp⟩ | ⟨e, r⟩ | ⟨e, r, wp⟩
  · show _ ∈ branchesC c e
    obtain ⟨⟨-, hn⟩, -⟩ := h
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    refine List.mem_flatMap.mpr ⟨s, ?_, List.mem_flatMap.mpr ⟨m, ?_, List.mem_map.mpr ⟨o, ?_, rfl⟩⟩⟩
    · rcases hn with ⟨v, -, -, rfl, -⟩ | ⟨-, -, -, hs, -⟩ | ⟨x, -, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
      · simp
      · rcases hs with rfl | ⟨s', hs', rfl⟩
        · simp
        · have := (Graph.mem_S _).mp hs'
          simp [(hm s').mpr this.1, this.2]
      all_goals simp
    · rcases hn with ⟨v, -, -, -, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨x, hx, -, -, hms, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩
      · simp
      · simp
      · rcases hms with rfl | ⟨w, hw, rfl⟩
        · simp
        · rw [coOf_eq (Ev.isReadOf_iff.mp hx).2]
          simp [hw]
      all_goals simp
    · rcases hn with ⟨v, -, hv, -, -, rfl⟩ | ⟨-, -, rfl, -⟩ | ⟨x, -, -, rfl, -⟩ | ⟨-, -, -, rfl, -⟩ | ⟨-, -, -, rfl⟩
      · simp [Must.mem_ndList, hv]

      all_goals simp
  · show _ ∈ branchesC c e
    obtain ⟨x, -, hx, hv, -⟩ := h
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    refine List.mem_map.mpr ⟨wp, ?_, rfl⟩
    cases wp with
    | init => simp
    | w p =>
      rw [coOf_eq (Ev.isWriteOf_iff.mp hx).2]
      simpa [ValidPos] using hv
  · show _ ∈ branchesC c e
    obtain ⟨-, -, hg, -⟩ := h
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    exact List.mem_map.mpr ⟨r, ((hm.add e none none none) r).mpr hg.mem, rfl⟩
  · show _ ∈ branchesC c e
    obtain ⟨x, -, hx, hg, hv, -⟩ := h
    refine List.mem_append_right _ ?_
    refine List.mem_flatMap.mpr ⟨r, ((hm.add e none none none) r).mpr hg.mem,
      List.mem_map.mpr ⟨wp, ?_, rfl⟩⟩
    cases wp with
    | init => simp
    | w p =>
      rw [coOf_eq (Ev.isWriteOf_iff.mp hx).2]
      have hv' : p ∈ _ := hv
      simp only [Graph.remove, restrict_co, List.mem_filter] at hv'
      simp [hv'.1]

/-- Every enabled branch is a candidate (`mem_cands`, executable form). -/
theorem mem_branchesC {P : Program Q} {tie : Tie Q} {c d : Config Q} {b : Branch Q}
    (hc : c.Inv Model.sc P) (h : BranchStep Model.sc tie P c b d) : b ∈ branchesC c b.ev :=
  mem_branchesN hc (branchStep_iff_N.mp h)

/-! ### The successor function -/

/-- The successor function of a scheduler `next`, a consistency test `consB` and a tie `tie`:
`none` without next event, else the successors of the enabled candidate branches. -/
def succB (consB : Graph Q → Bool) (tie : Tie Q) (next : Graph Q → Option (Ev Q)) (c : Config Q) :
    Option (List (Config Q)) :=
  match next c.G with
  | none => none
  | some e => some (((branchesC c e).dedup.filter (fun b => decide (BranchStepB consB tie c b))).map
      (applyC c))

/-- **The executable successor function**: `none` without next event, else the successors of
the enabled candidate branches (Must's `stepM`). -/
def succC (T : Sel Q) (P : Program Q) (c : Config Q) : Option (List (Config Q)) :=
  succB Graph.consSCB (tieC T) (nextPC P) c

/-- **The successor function of a scheduler is duplicate-free and is the `StepN`-successor set**,
on configurations with `InvE`: for a scheduler `sch` with `SchedSel`, an executable scheduler
`nextB`, a consistency test `consB` and a tie `tieB` that agree with `sch`, `N.cons` and `tie` on
supported, `co`-located graphs. -/
theorem succB_spec_inv {N : ModelX Q} {P : Program Q} {pend : Graph Q → Ev Q → Prop}
    {sch : Graph Q → Option (Ev Q)} (hSc : SchedSel N P pend sch) {consB : Graph Q → Bool}
    (hcons : ∀ G : Graph Q, G.Supp → G.CoLoc → (consB G = true ↔ N.cons G)) {tieB tie : Tie Q}
    (htie : ∀ X : Graph Q, X.Supp → X.CoLoc → ∀ e, tieB X e = tie X e)
    {nextB : Graph Q → Option (Ev Q)} (hnext : ∀ G : Graph Q, G.Supp → G.CoLoc → nextB G = sch G)
    {c : Config Q} (hc : c.InvE N P) :
    (succB consB tieB nextB c = none ↔ sch c.G = none) ∧
      ∀ l, succB consB tieB nextB c = some l → l.Nodup ∧
        ∀ d, d ∈ l ↔ StepN N tie sch c d := by
  have hg : c.Good := ⟨hc.mem, hc.wf.supp, hc.wf.coLoc⟩
  have hN := hnext c.G hg.supp hg.coLoc
  unfold succB
  rw [hN]
  rcases hn : sch c.G with _ | e
  · simp
  refine ⟨by simp, fun l hl => ?_⟩
  simp only [Option.some.injEq] at hl
  subst hl
  have hen : ∀ b ∈ (branchesC c e).dedup, BranchStepB consB tieB c b ↔
      BranchStepN N tie sch c b (b.apply c) := fun b hb =>
    branchStepB_iff hcons htie hg (by rw [hn, ev_of_mem_branchesC (List.mem_dedup.mp hb)])
  refine ⟨?_, fun d => ?_⟩
  · refine ((List.nodup_dedup _).filter _).map_on fun x hx y hy hxy => ?_
    obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
    obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
    have hx' := (hen x hx1).mp (of_decide_eq_true hx2)
    have hy' := (hen y hy1).mp (of_decide_eq_true hy2)
    rw [applyC_eq hg.lists, applyC_eq hg.lists] at hxy
    rw [hxy] at hx'
    exact StepN.branch_inj hSc hc hx' hy'
  · rw [List.mem_map, stepN_iff_branch]
    constructor
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨hb1, hb2⟩ := List.mem_filter.mp hb
      rw [applyC_eq hg.lists]
      exact ⟨b, (hen b hb1).mp (of_decide_eq_true hb2)⟩
    · rintro ⟨b, hb⟩
      have hev : b.ev = e := Option.some.inj (hb.next.symm.trans hn)
      have hd := hb.eq_apply
      subst hd
      have hmem : b ∈ (branchesC c e).dedup := List.mem_dedup.mpr (hev ▸ mem_branchesN hc hb)
      refine ⟨b, List.mem_filter.mpr ⟨hmem, decide_eq_true ((hen b hmem).mpr hb)⟩,
        applyC_eq hg.lists b⟩

theorem succC_spec_inv (T : Sel Q) {P : Program Q} {c : Config Q} (hc : c.Inv Model.sc P) :
    (succC T P c = none ↔ Model.sc.nextP P c.G = none) ∧
      ∀ l, succC T P c = some l → l.Nodup ∧
        ∀ d, d ∈ l ↔ StepX Model.sc (tieOf Model.sc T) P c d :=
  succB_spec_inv (N := (Model.sc : Model Q).toModelX) (sch := Model.sc.nextP P)
    (tie := tieOf Model.sc T) (schedSel_nextP _ P) (fun _ hS hC => Graph.consSCB_iff hS hC)
    (fun _ hS hC e => tieC_eq T hS hC e) (fun _ hS hC => nextPC_eq P hS hC) hc

/-- **`SuccSpec` for the executable successor function.** -/
theorem succC_spec (T : Sel Q) {P : Program Q} :
    SuccSpec Model.sc (tieOf Model.sc T) P (succC T P) := fun _ hc => succC_spec_inv T hc.sound

/-- The executable explorer. -/
def exploreXC (T : Sel Q) (P : Program Q) (fuel : ℕ) : ResultX Q := exploreX (succC T P) fuel

/-- **`exploreXC_spec`** (runnable): for `Model.sc`, every selection and every
bounded program, with a fuel of at least the number of reachable configurations the executable
explorer completes its search, reports pairwise distinct graphs, exactly `Model.sc.Sem P`, and
visits every reachable configuration once, with pairwise distinct graphs. -/
theorem exploreXC_spec (T : Sel Q) {P : Program Q} {k : ℕ} (hb : P.Bounded k) {fuel : ℕ}
    (hfuel : {c | ReachX Model.sc (tieOf Model.sc T) P c}.ncard ≤ fuel) :
    (exploreXC T P fuel).exhausted = false ∧
      ((exploreXC T P fuel).reported.map Config.G).Nodup ∧
      (∀ G, G ∈ (exploreXC T P fuel).reported.map Config.G ↔ Model.sc.Sem P G) ∧
      ((exploreXC T P fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreXC T P fuel).seen ↔ ReachX Model.sc (tieOf Model.sc T) P c) :=
  exploreX_spec (succC_spec T) (tieQ9_tieOf _ T) hb hfuel

/-- Soundness of the executable explorer for every fuel. -/
theorem exploreXC_sound (T : Sel Q) {P : Program Q} {fuel : ℕ} :
    (∀ x ∈ (exploreXC T P fuel).seen, ReachX Model.sc (tieOf Model.sc T) P x) ∧
      ∀ x ∈ (exploreXC T P fuel).reported, Model.sc.Sem P x.G :=
  exploreX_sound (succC_spec T)

/-- The conditional form: any fuel with which the run reports no exhaustion. -/
theorem exploreXC_spec_of_not_exhausted (T : Sel Q) {P : Program Q} {k : ℕ} (hb : P.Bounded k)
    {fuel : ℕ} (hex : (exploreXC T P fuel).exhausted = false) :
    ((exploreXC T P fuel).reported.map Config.G).Nodup ∧
      (∀ G, G ∈ (exploreXC T P fuel).reported.map Config.G ↔ Model.sc.Sem P G) ∧
      ((exploreXC T P fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreXC T P fuel).seen ↔ ReachX Model.sc (tieOf Model.sc T) P c) ∧
      (∀ c, c ∈ (exploreXC T P fuel).reported ↔
        ReachX Model.sc (tieOf Model.sc T) P c ∧ Model.sc.nextP P c.G = none) :=
  exploreX_spec_of_not_exhausted (succC_spec T) (tieQ9_tieOf _ T) hb hex

end Mixed.Pf

#print axioms Mixed.Pf.revCondC_iff
#print axioms Mixed.Pf.revGuardC_iff
#print axioms Mixed.Pf.branchStepB_iff
#print axioms Mixed.Pf.succB_spec_inv
#print axioms Mixed.Pf.branchStepC_iff
#print axioms Mixed.Pf.mem_branchesC
#print axioms Mixed.Pf.succC_spec
#print axioms Mixed.Pf.exploreXC_spec
#print axioms Mixed.Pf.exploreXC_sound
#print axioms Mixed.Pf.exploreXC_spec_of_not_exhausted
