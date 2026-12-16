import Mazurkiewicz.Mixed.Proof.Finite
import Mazurkiewicz.Mixed.Proof.Ties
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Set.Card

/-!
# Mixed: the explorer and `exploreX_spec` (Must's `ExploreM.lean`)

Mirrors Must's `ExploreC.dfs`/`explore` and `ExploreM.lean` (`dfs_succ`, `dfs_exhausted`,
`Covers`, `dfsFold_spec`, `dfs_spec`, `desc_iff`, `card_descF`, `dfsFold_fuel`, `dfs_fuel`,
`dfs_sound`, `explore_not_exhausted`, `exploreM_spec`), proof by proof. Must's `Result`, `dfs`,
`descF` are over `Must.Config` and cannot be used as is.

* `dfsX succ`, `exploreX succ P fuel`: the depth-first search over a successor function
  `succ : Config Q → Option (List (Config Q))` (`none`: no next event), `fuel` the global visit
  budget (also the depth bound, Must's convention). Executable for every executable `succ`.
* `SuccSpec M tie P succ`: on reachable configurations, `succ c = none ↔ nextP = none`, and a
  returned list is duplicate-free with exactly the `StepX`-successors as members.
* `succX M tie P`: the branch enumeration. Candidates `cands c e` (a finite set of branches:
  sources from `S`, `⊥`; memory sources from the events, `init`; outcomes from `ndSet`;
  positions from the events, `init`; revisitees from the events), filtered by `BranchStep`, then
  mapped by `Branch.apply`. `succX_spec`: `SuccSpec`, by `stepX_iff_branch` (members) and
  `StepX.branch_inj` (no duplicates). `succX` is classical (it decides `BranchStep`, which
  contains `M.cons`, `nextP` and `RevCond`).
* `SuccSpecR St term succ`, `SearchR St term`: a successor function and a search given by a step
  relation `St` and a terminal test `term`. `dfsR_spec`, `exploreR_not_exhausted`,
  `exploreR_spec_of_not_exhausted`, `exploreR_sound`: the depth-first search for such a search;
  the `StepX` statements below are their instances (`succSpec_iff`, `searchR_X`).
* `exploreX_spec`: with `TieQ9`, `P.Bounded n`, `SuccSpec` and a fuel of at least the number of
  reachable configurations (finite, `reachX_finite`), the search completes, the reported graphs
  are pairwise distinct and are exactly `M.Sem P`, and the visited configurations are exactly the
  reachable ones, with pairwise distinct graphs. `exploreX_spec_succX`: the same for `succX`,
  without the `SuccSpec` hypothesis; `exploreX_spec_sc`: `Model.sc` with each selection.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : Model Q} {P : Program Q} {tie : Tie Q}

/-! ### Branch enumeration -/

/-- The successor of a branch (the last conjunct of `BranchStep`). -/
noncomputable def Branch.apply (c : Config Q) : Branch Q → Config Q
  | .nr e src msrc out => c.add e src msrc out
  | .nrW e wp => c.addAt e wp
  | .revS e r => (c.add e none none none).revisitCfgS r e
  | .revW e r wp => (c.add e none none none).revisitCfgW r e wp

theorem BranchStepN.eq_apply {N : ModelX Q} {sch : Graph Q → Option (Ev Q)} {c d : Config Q}
    {b : Branch Q} (h : BranchStepN N tie sch c b d) : d = b.apply c := by
  rcases b with ⟨e, s, m, o⟩ | ⟨e, wp⟩ | ⟨e, r⟩ | ⟨e, r, wp⟩
  · exact h.2
  · obtain ⟨_, _, _, _, _, h⟩ := h; exact h
  · exact h.2.2.2.2
  · obtain ⟨_, _, _, _, _, _, h⟩ := h; exact h

theorem BranchStep.eq_apply {c d : Config Q} {b : Branch Q} (h : BranchStep M tie P c b d) :
    d = b.apply c :=
  (branchStep_iff_N.mp h).eq_apply

open Classical in
/-- The candidate branches at `c` for the next event `e`. -/
noncomputable def cands (c : Config Q) (e : Ev Q) : Finset (Branch Q) :=
  let srcs : Finset (Option (Src Q)) :=
    insert none (insert (some .bot) (c.G.S.image (fun s => some (.snd s))))
  let msrcs : Finset (Option (MSrc Q)) :=
    insert none (insert (some .init) (c.G.events.image (fun w => some (.w w))))
  let outs : Finset (Option Val) := insert none (e.ndSet.image some)
  let E := (c.add e none none none).G.events
  let wps : Finset (MSrc Q) := insert .init (E.image .w)
  ((srcs ×ˢ msrcs ×ˢ outs).image (fun p => Branch.nr e p.1 p.2.1 p.2.2)) ∪
    (wps.image (Branch.nrW e)) ∪ (E.image (Branch.revS e)) ∪
    ((E ×ˢ wps).image (fun p => Branch.revW e p.1 p.2))

/-- Every enabled branch is a candidate for its event. -/
theorem mem_cands {c d : Config Q} {b : Branch Q} (hc : c.Inv M P)
    (h : BranchStep M tie P c b d) : b ∈ cands c b.ev := by
  classical
  have hE : ∀ y, y ∈ c.G.events → y ∈ (c.add b.ev none none none).G.events := fun y hy => by
    simp [Config.add, hy]
  rcases b with ⟨e, s, m, o⟩ | ⟨e, wp⟩ | ⟨e, r⟩ | ⟨e, r, wp⟩
  · obtain ⟨⟨-, hn⟩, -⟩ := h
    simp only [cands, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_insert]
    refine Or.inl (Or.inl (Or.inl ⟨(s, m, o), ⟨?_, ?_, ?_⟩, rfl⟩))
    · rcases hn with ⟨v, -, -, rfl, -⟩ | ⟨-, -, -, hs, -⟩ | ⟨x, -, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
      · exact Or.inl rfl
      · rcases hs with rfl | ⟨s', hs', rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨s', hs', rfl⟩)
      all_goals exact Or.inl rfl
    · rcases hn with ⟨v, -, -, -, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨x, -, -, -, hm, -⟩ | ⟨-, -, rfl, -⟩ | ⟨-, -, rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inl rfl
      · rcases hm with rfl | ⟨w, hw, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨w, hc.wf.co_sub hw, rfl⟩)
      all_goals exact Or.inl rfl
    · rcases hn with ⟨v, -, hv, -, -, rfl⟩ | ⟨-, -, rfl, -⟩ | ⟨x, -, -, rfl, -⟩ | ⟨-, -, -, rfl, -⟩ | ⟨-, -, -, rfl⟩
      · exact Or.inr ⟨v, hv, rfl⟩
      all_goals exact Or.inl rfl
  · obtain ⟨x, -, -, hv, -⟩ := h
    simp only [cands, Finset.mem_union, Finset.mem_image, Finset.mem_insert]
    refine Or.inl (Or.inl (Or.inr ⟨wp, ?_, rfl⟩))
    cases wp with
    | init => exact Or.inl rfl
    | w p => exact Or.inr ⟨p, hE p (hc.wf.co_sub hv), rfl⟩
  · obtain ⟨-, -, hg, -⟩ := h
    simp only [cands, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨r, hg.mem, rfl⟩)
  · obtain ⟨x, -, -, hg, hv, -⟩ := h
    simp only [cands, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_insert]
    refine Or.inr ⟨(r, wp), ⟨hg.mem, ?_⟩, rfl⟩
    cases wp with
    | init => exact Or.inl rfl
    | w p =>
      refine Or.inr ⟨p, ?_, rfl⟩
      have hv' : p ∈ _ := hv
      simp only [Graph.remove, restrict_co, List.mem_filter, decide_eq_true_eq, restrict_events,
        Finset.mem_inter, Finset.mem_sdiff] at hv'
      exact hv'.2.1

open Classical in
/-- The successor list: `none` without next event, else the successors of the enabled
candidate branches. -/
noncomputable def succX (M : Model Q) (tie : Tie Q) (P : Program Q) (c : Config Q) :
    Option (List (Config Q)) :=
  match M.nextP P c.G with
  | none => none
  | some e => some (((cands c e).filter (fun b => BranchStep M tie P c b (b.apply c))).toList.map
      (Branch.apply c))

/-- The specification of a successor function. -/
def SuccSpec (M : Model Q) (tie : Tie Q) (P : Program Q)
    (succ : Config Q → Option (List (Config Q))) : Prop :=
  ∀ c, ReachX M tie P c → (succ c = none ↔ M.nextP P c.G = none) ∧
    ∀ l, succ c = some l → l.Nodup ∧ ∀ d, d ∈ l ↔ StepX M tie P c d

/-- **The branch enumeration is duplicate-free and is the `StepX`-successor set** (Must's
`stepM_spec`), on configurations with `Inv`. -/
theorem succX_spec_inv {c : Config Q} (hc : c.Inv M P) :
    (succX M tie P c = none ↔ M.nextP P c.G = none) ∧
      ∀ l, succX M tie P c = some l → l.Nodup ∧ ∀ d, d ∈ l ↔ StepX M tie P c d := by
  classical
  unfold succX
  rcases hn : M.nextP P c.G with _ | e
  · simp
  refine ⟨by simp, fun l hl => ?_⟩
  simp only [Option.some.injEq] at hl
  subst hl
  refine ⟨?_, fun d => ?_⟩
  · refine (Finset.nodup_toList _).map_on fun x hx y hy hxy => ?_
    have hx' := (Finset.mem_filter.mp (Finset.mem_toList.mp hx)).2
    have hy' := (Finset.mem_filter.mp (Finset.mem_toList.mp hy)).2
    rw [hxy] at hx'
    exact StepX.branch_inj hc hx' hy'
  · rw [List.mem_map, stepX_iff_branch]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, (Finset.mem_filter.mp (Finset.mem_toList.mp hb)).2⟩
    · rintro ⟨b, hb⟩
      have hev : b.ev = e := Option.some.inj (hb.next.symm.trans hn)
      have hd := hb.eq_apply
      subst hd
      refine ⟨b, Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨?_, ?_⟩), rfl⟩
      · rw [← hev]; exact mem_cands hc hb
      · convert hb using 1

theorem succX_spec : SuccSpec M tie P (succX M tie P) := fun _ hc => succX_spec_inv hc.sound

/-! ### The depth-first search -/

/-- The explorer's state (Must's `Result`, without the depth and size statistics). -/
structure ResultX (Q : Type) where
  /-- remaining fuel -/
  fuel : ℕ
  /-- the reported configurations -/
  reported : List (Config Q) := []
  /-- visited configurations -/
  visited : ℕ := 0
  /-- configurations with a next event and no successor -/
  dead : ℕ := 0
  /-- fuel exhausted -/
  exhausted : Bool := false
  /-- the visited configurations, in visiting order -/
  seen : List (Config Q) := []

/-- `Visit`, depth-first (Must's `dfs`): the first argument bounds the depth, `fuel` the number
of visits. -/
def dfsX (succ : Config Q → Option (List (Config Q))) : ℕ → Config Q → ResultX Q → ResultX Q
  | 0, _, r => { r with exhausted := true }
  | n + 1, c, r =>
    if r.fuel = 0 then { r with exhausted := true } else
    let r : ResultX Q := { r with
      fuel := r.fuel - 1
      visited := r.visited + 1
      seen := r.seen ++ [c] }
    match succ c with
    | none => { r with reported := r.reported ++ [c] }
    | some [] => { r with dead := r.dead + 1 }
    | some l => l.foldl (fun r c' => dfsX succ n c' r) r

/-- The explorer from the empty configuration with `fuel` visits (Must's `explore`). -/
def exploreX (succ : Config Q → Option (List (Config Q))) (fuel : ℕ) : ResultX Q :=
  dfsX succ fuel Config.init { fuel := fuel }

variable {succ : Config Q → Option (List (Config Q))}

/-- The fold over the successors in `dfsX`. -/
abbrev dfsFoldX (succ : Config Q → Option (List (Config Q))) (n : ℕ) (l : List (Config Q))
    (r : ResultX Q) : ResultX Q :=
  l.foldl (fun r c' => dfsX succ n c' r) r

/-- The visit of `c` (the bookkeeping of `dfsX` before the successors). -/
def visitX (r : ResultX Q) (c : Config Q) : ResultX Q :=
  { r with fuel := r.fuel - 1, visited := r.visited + 1, seen := r.seen ++ [c] }

theorem dfsX_succ (n : ℕ) (c : Config Q) (r : ResultX Q) :
    dfsX succ (n + 1) c r =
      if r.fuel = 0 then { r with exhausted := true } else
      match succ c with
      | none => { visitX r c with reported := r.reported ++ [c] }
      | some [] => { visitX r c with dead := r.dead + 1 }
      | some (a :: l) => dfsFoldX succ n (a :: l) (visitX r c) := by
  simp only [dfsX, visitX, dfsFoldX]
  split_ifs
  · rfl
  · rcases succ c with _ | _ | ⟨a, l⟩ <;> rfl

theorem dfsX_exhausted :
    ∀ (n : ℕ) (c : Config Q) (r : ResultX Q), r.exhausted = true →
      (dfsX succ n c r).exhausted = true
  | 0, _, _, _ => rfl
  | n + 1, c, r, h => by
    have hf : ∀ (l : List (Config Q)) (r : ResultX Q), r.exhausted = true →
        (dfsFoldX succ n l r).exhausted = true := by
      intro l
      induction l with
      | nil => exact fun r h => h
      | cons a l ih => exact fun r h => ih _ (dfsX_exhausted n a r h)
    unfold dfsX
    split_ifs
    · rfl
    · split
      · exact h
      · exact h
      · exact hf _ _ h

theorem dfsFoldX_exhausted (n : ℕ) :
    ∀ (l : List (Config Q)) (r : ResultX Q), r.exhausted = true →
      (dfsFoldX succ n l r).exhausted = true := by
  intro l
  induction l with
  | nil => exact fun r h => h
  | cons a l ih => exact fun r h => ih _ (dfsX_exhausted n a r h)

/-- Terminal for the explorer: `succ` is `none`. -/
abbrev termX (succ : Config Q → Option (List (Config Q))) (x : Config Q) : Bool :=
  (succ x).isNone

/-- Must's `Covers`. -/
structure CoversX (succ : Config Q → Option (List (Config Q))) (r r' : ResultX Q)
    (R : Config Q → Prop) (L : List (Config Q)) : Prop where
  seen : r'.seen = r.seen ++ L
  reported : r'.reported = r.reported ++ L.filter (termX succ)
  fuel : r'.fuel + L.length = r.fuel
  nodup : L.Nodup
  mem : ∀ x, x ∈ L ↔ R x

/-- No cycle through a reachable configuration (Must's `StepM.not_back`). -/
theorem StepX.not_back (hT : TieQ9 M tie) {c d : Config Q} (hc : ReachX M tie P c)
    (hs : StepX M tie P c d) : ¬ ReflTransGen (StepX M tie P) d c := fun h =>
  StepX.transGen_irrefl hT hc.sound (TransGen.head' hs h)

/-- The configurations of `U` reachable from `c` by `R` (Must's `descF`). -/
noncomputable def descFX (U : Finset (Config Q)) (R : Config Q → Config Q → Prop) (c : Config Q) :
    Finset (Config Q) :=
  @Finset.filter _ (fun x => ReflTransGen R c x) (Classical.decPred _) U

theorem mem_descFX {U : Finset (Config Q)} {R : Config Q → Config Q → Prop} {c x : Config Q} :
    x ∈ descFX U R c ↔ x ∈ U ∧ ReflTransGen R c x := by
  unfold descFX
  classical
  exact Finset.mem_filter

/-- The specification of a successor function for a step relation `St` and a terminal test
`term`, on the configurations reachable by `St` (`SuccSpec` is the instance for `StepX` and
`nextP = none`). -/
def SuccSpecR (St : Config Q → Config Q → Prop) (term : Config Q → Prop)
    (succ : Config Q → Option (List (Config Q))) : Prop :=
  ∀ c, ReflTransGen St Config.init c → (succ c = none ↔ term c) ∧
    ∀ l, succ c = some l → l.Nodup ∧ ∀ d, d ∈ l ↔ St c d

/-- The facts about a search `St` with terminal test `term` that the depth-first search uses:
terminal configurations have no step, no step leads back, and the descendants of two different
successors of a reachable configuration are disjoint. -/
structure SearchR (St : Config Q → Config Q → Prop) (term : Config Q → Prop) : Prop where
  /-- a reachable terminal configuration has no step -/
  stuck : ∀ c d, ReflTransGen St Config.init c → term c → ¬ St c d
  /-- no step from a reachable configuration leads back -/
  not_back : ∀ c d, ReflTransGen St Config.init c → St c d → ¬ ReflTransGen St d c
  /-- the descendants of two successors are disjoint unless the successors are equal -/
  disj : ∀ c d₁ d₂ x, ReflTransGen St Config.init c → St c d₁ → St c d₂ →
    ReflTransGen St d₁ x → ReflTransGen St d₂ x → d₁ = d₂

theorem succSpec_iff {succ : Config Q → Option (List (Config Q))} :
    SuccSpec M tie P succ ↔ SuccSpecR (StepX M tie P) (fun c => M.nextP P c.G = none) succ :=
  Iff.rfl

/-- `SearchR` for `StepX`. -/
theorem searchR_X (hT : TieQ9 M tie) {k : ℕ} (hb : P.Bounded k) :
    SearchR (StepX M tie P) (fun c => M.nextP P c.G = none) where
  stuck _ _ _ hn hs := by
    have h := (stepX_iff_branch.mp hs).choose_spec.next
    rw [hn] at h
    cases h
  not_back _ _ hc hs := StepX.not_back hT hc hs
  disj _ _ _ _ hc h₁ h₂ hx₁ hx₂ := StepX.desc_disjoint hT hb hc h₁ h₂ hx₁ hx₂

section SpecR

variable {St : Config Q → Config Q → Prop} {term : Config Q → Prop}
  (hS : SuccSpecR St term succ) (hR : SearchR St term)
include hS hR

theorem dfsFoldR_spec {n : ℕ}
    (ih : ∀ (c : Config Q) (r : ResultX Q), ReflTransGen St Config.init c →
      (dfsX succ n c r).exhausted = false →
      ∃ L, CoversX succ r (dfsX succ n c r) (ReflTransGen (St) c) L)
    {c : Config Q} (hcR : ReflTransGen St Config.init c) :
    ∀ (l : List (Config Q)) (r : ResultX Q), (∀ a ∈ l, St c a) → l.Nodup →
      (dfsFoldX succ n l r).exhausted = false →
      ∃ L, CoversX succ r (dfsFoldX succ n l r)
        (fun x => ∃ a ∈ l, ReflTransGen (St) a x) L := by
  intro l
  induction l with
  | nil =>
    intro r _ _ _
    exact ⟨[], ⟨by simp, by simp, by simp, List.nodup_nil, by simp⟩⟩
  | cons a l ihl =>
    intro r hl hnd hex
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    have hex₁ : (dfsX succ n a r).exhausted = false := by
      cases h : (dfsX succ n a r).exhausted
      · rfl
      · have := dfsFoldX_exhausted (succ := succ) n l _ h
        simp only [dfsFoldX, List.foldl_cons] at hex
        rw [this] at hex
        cases hex
    have haR : ReflTransGen St Config.init a := ReflTransGen.tail hcR (hl a (.head _))
    obtain ⟨L₁, h₁⟩ := ih a r haR hex₁
    obtain ⟨L₂, h₂⟩ := ihl _ (fun b hb => hl b (.tail _ hb)) hnd' hex
    refine ⟨L₁ ++ L₂, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · simp only [dfsFoldX, List.foldl_cons] at h₂ ⊢
      rw [h₂.seen, h₁.seen, List.append_assoc]
    · simp only [dfsFoldX, List.foldl_cons] at h₂ ⊢
      rw [h₂.reported, h₁.reported, List.filter_append, List.append_assoc]
    · have e₁ := h₁.fuel
      have e₂ := h₂.fuel
      simp only [dfsFoldX, List.foldl_cons] at e₂ ⊢
      simp only [List.length_append]
      omega
    · refine List.nodup_append.mpr ⟨h₁.nodup, h₂.nodup, fun x hx₁ y hx₂ hxy => ?_⟩
      subst hxy
      obtain ⟨b, hbl, hbx⟩ := (h₂.mem x).mp hx₂
      have hax := (h₁.mem x).mp hx₁
      have hab := hR.disj _ _ _ _ hcR (hl a (.head _)) (hl b (.tail _ hbl)) hax hbx
      subst hab
      exact ha hbl
    · intro x
      rw [List.mem_append, h₁.mem, h₂.mem]
      simp only [List.mem_cons, exists_eq_or_imp]

/-- **`dfsR_spec`** (Must's `dfs_spec`), for a search `St`: a call from a reachable configuration `c` that does not
report exhaustion visits exactly the configurations reachable from `c`, each once, and reports
exactly the terminal ones among them, in visiting order. -/
theorem dfsR_spec :
    ∀ (n : ℕ) (c : Config Q) (r : ResultX Q), ReflTransGen St Config.init c →
      (dfsX succ n c r).exhausted = false →
      ∃ L, CoversX succ r (dfsX succ n c r) (ReflTransGen (St) c) L
  | 0, _, _, _, hex => by simp [dfsX] at hex
  | n + 1, c, r, hcR, hex => by
    have ih := dfsR_spec n
    by_cases hf : r.fuel = 0
    · simp [dfsX, hf] at hex
    have hnone : ∀ x, St c x → succ c ≠ none := fun x hx h =>
      hR.stuck c x hcR ((hS c hcR).1.mp h) hx
    rw [dfsX_succ] at hex ⊢
    simp only [hf, ↓reduceIte] at hex ⊢
    rcases hs : succ c with _ | l
    · refine ⟨[c], ⟨rfl, by simp [termX, hs], by simp [visitX]; omega, List.nodup_singleton _,
        fun x => ?_⟩⟩
      rw [List.mem_singleton]
      constructor
      · rintro rfl
        exact .refl
      · intro h
        rcases ReflTransGen.cases_head h with h | ⟨y, hy, -⟩
        · exact h.symm
        · exact absurd hs (hnone y hy)
    obtain ⟨hnd, hmem⟩ := (hS c hcR).2 l hs
    have hterm : termX succ c = false := by simp [termX, hs]
    have hdesc : ∀ x, ReflTransGen (St) c x ↔
        x = c ∨ ∃ a ∈ l, ReflTransGen (St) a x := by
      intro x
      constructor
      · intro h
        rcases ReflTransGen.cases_head h with h | ⟨y, hy, hyx⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨y, (hmem y).mpr hy, hyx⟩
      · rintro (rfl | ⟨a, ha, hax⟩)
        · exact .refl
        · exact ReflTransGen.head ((hmem a).mp ha) hax
    have hnotin : ∀ a ∈ l, ¬ ReflTransGen (St) a c := fun a ha =>
      hR.not_back _ _ hcR ((hmem a).mp ha)
    cases l with
    | nil =>
      refine ⟨[c], ⟨rfl, by simp [hterm, visitX], by simp [visitX]; omega,
        List.nodup_singleton _, fun x => ?_⟩⟩
      rw [hdesc x, List.mem_singleton]
      simp
    | cons a l =>
      simp only [hs] at hex ⊢
      obtain ⟨L, hL⟩ := dfsFoldR_spec hS hR ih hcR (a :: l) (visitX r c)
        (fun b hb => (hmem b).mp hb) hnd hex
      refine ⟨c :: L, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
      · rw [hL.seen, visitX, List.append_assoc, List.singleton_append]
      · rw [hL.reported, List.filter_cons, hterm]
        rfl
      · have := hL.fuel
        have hv : (visitX r c).fuel = r.fuel - 1 := rfl
        simp only [List.length_cons]
        omega
      · refine List.nodup_cons.mpr ⟨fun hc' => ?_, hL.nodup⟩
        obtain ⟨b, hb, hbc⟩ := (hL.mem c).mp hc'
        exact hnotin b hb hbc
      · intro x
        rw [List.mem_cons, hL.mem, hdesc x]

/-- Must's `card_descF`. -/
theorem card_descFR (U : Finset (Config Q)) (hU : ∀ x, ReflTransGen St Config.init x → x ∈ U) {c : Config Q}
    (hcR : ReflTransGen St Config.init c) {l : List (Config Q)} (hs : succ c = some l) :
    (descFX U (St) c).card =
      1 + (l.map fun a => (descFX U (St) a).card).sum := by
  classical
  obtain ⟨hnd, hmem⟩ := (hS c hcR).2 l hs
  have key : descFX U (St) c =
      insert c (l.toFinset.biUnion (descFX U (St))) := by
    ext x
    rw [Finset.mem_insert, Finset.mem_biUnion, mem_descFX]
    constructor
    · rintro ⟨-, h⟩
      rcases ReflTransGen.cases_head h with h | ⟨y, hy, hyx⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨y, List.mem_toFinset.mpr ((hmem y).mpr hy), mem_descFX.mpr
          ⟨hU x (hcR.trans (ReflTransGen.head hy hyx)), hyx⟩⟩
    · rintro (rfl | ⟨a, ha, hx⟩)
      · exact ⟨hU x hcR, .refl⟩
      · exact ⟨(mem_descFX.mp hx).1,
          ReflTransGen.head ((hmem a).mp (List.mem_toFinset.mp ha)) (mem_descFX.mp hx).2⟩
  have hnot : c ∉ l.toFinset.biUnion (descFX U (St)) := by
    intro h
    obtain ⟨a, ha, hx⟩ := Finset.mem_biUnion.mp h
    exact hR.not_back _ _ hcR ((hmem a).mp (List.mem_toFinset.mp ha)) (mem_descFX.mp hx).2
  rw [key, Finset.card_insert_of_notMem hnot, Finset.card_biUnion, List.sum_toFinset _ hnd,
    add_comm]
  intro a ha b hb' hab
  rw [Function.onFun]
  refine Finset.disjoint_left.mpr fun x hxa hxb => hab ?_
  exact hR.disj _ _ _ _ hcR ((hmem a).mp (List.mem_toFinset.mp (Finset.mem_coe.mp ha)))
    ((hmem b).mp (List.mem_toFinset.mp (Finset.mem_coe.mp hb'))) (mem_descFX.mp hxa).2
    (mem_descFX.mp hxb).2

/-- Must's `dfsFold_fuel`. -/
theorem dfsFoldR_fuel (U : Finset (Config Q)) (hU : ∀ x, ReflTransGen St Config.init x → x ∈ U) {n : ℕ}
    (ih : ∀ (c : Config Q) (r : ResultX Q), ReflTransGen St Config.init c →
      r.exhausted = false → (descFX U (St) c).card ≤ n →
      (descFX U (St) c).card ≤ r.fuel →
      (dfsX succ n c r).exhausted = false)
    {c : Config Q} (hcR : ReflTransGen St Config.init c) :
    ∀ (l : List (Config Q)) (r : ResultX Q), (∀ a ∈ l, St c a) →
      r.exhausted = false → (∀ a ∈ l, (descFX U (St) a).card ≤ n) →
      (l.map fun a => (descFX U (St) a).card).sum ≤ r.fuel →
      (dfsFoldX succ n l r).exhausted = false := by
  intro l
  induction l with
  | nil => exact fun r _ hr _ _ => hr
  | cons a l ihl =>
    intro r hl hr hn hf
    simp only [List.map_cons, List.sum_cons] at hf
    have haR : ReflTransGen St Config.init a := ReflTransGen.tail hcR (hl a (.head _))
    have h1 := ih a r haR hr (hn a (.head _)) (by omega)
    obtain ⟨L, hL⟩ := dfsR_spec hS hR n a r haR h1
    have hlen : L.length = (descFX U (St) a).card := by
      classical
      rw [← List.toFinset_card_of_nodup hL.nodup]
      congr 1
      ext x
      rw [List.mem_toFinset, hL.mem, mem_descFX]
      exact ⟨fun h => ⟨hU x (haR.trans h), h⟩, fun h => h.2⟩
    have hfu := hL.fuel
    simp only [dfsFoldX, List.foldl_cons]
    exact ihl _ (fun b hb' => hl b (.tail _ hb')) h1 (fun b hb' => hn b (.tail _ hb'))
      (by omega)

/-- **Fuel** (Must's `dfs_fuel`): a call from a reachable configuration with depth bound and
fuel at least the number of its descendants does not exhaust. -/
theorem dfsR_fuel (U : Finset (Config Q)) (hU : ∀ x, ReflTransGen St Config.init x → x ∈ U) :
    ∀ (n : ℕ) (c : Config Q) (r : ResultX Q), ReflTransGen St Config.init c →
      r.exhausted = false → (descFX U (St) c).card ≤ n →
      (descFX U (St) c).card ≤ r.fuel →
      (dfsX succ n c r).exhausted = false
  | n, c, r, hcR, hr, hn, hf => by
    have hpos : 0 < (descFX U (St) c).card :=
      Finset.card_pos.mpr ⟨c, mem_descFX.mpr ⟨hU c hcR, .refl⟩⟩
    cases n with
    | zero => omega
    | succ n =>
      have hf0 : r.fuel ≠ 0 := by omega
      rw [dfsX_succ]
      simp only [hf0, ↓reduceIte]
      rcases hs : succ c with _ | l
      · exact hr
      rcases l with _ | ⟨a, l⟩
      · exact hr
      have hcard := card_descFR hS hR U hU hcR hs
      obtain ⟨-, hmem⟩ := (hS c hcR).2 _ hs
      refine dfsFoldR_fuel hS hR U hU (dfsR_fuel U hU n) hcR (a :: l) _
        (fun b hb' => (hmem b).mp hb') hr (fun b hbl => ?_) ?_
      · have := List.le_sum_of_mem (List.mem_map_of_mem
          (f := fun a => (descFX U (St) a).card) hbl)
        omega
      · have hv : (visitX r c).fuel = r.fuel - 1 := rfl
        omega

/-- **Termination with explicit fuel** (Must's `explore_not_exhausted`), for a search `St` with
finitely many reachable configurations. -/
theorem exploreR_not_exhausted (hfin : {c | ReflTransGen St Config.init c}.Finite) {fuel : ℕ}
    (hfuel : {c | ReflTransGen St Config.init c}.ncard ≤ fuel) :
    (exploreX succ fuel).exhausted = false := by
  have hU : ∀ x, ReflTransGen St Config.init x → x ∈ hfin.toFinset := fun x hx =>
    hfin.mem_toFinset.mpr hx
  have hcard : hfin.toFinset.card = {c | ReflTransGen St Config.init c}.ncard :=
    (Set.ncard_eq_toFinset_card _ hfin).symm
  have hD : (descFX hfin.toFinset St Config.init).card ≤ hfin.toFinset.card := by
    unfold descFX
    classical
    exact Finset.card_filter_le _ _
  exact dfsR_fuel hS hR hfin.toFinset hU fuel Config.init { fuel := fuel } .refl rfl
    (by omega) (by simp only; omega)

/-- **The run without exhaustion** for a search `St`: the visited configurations are exactly the
reachable ones, each once, and the reported ones are exactly the reachable terminal ones, each
once. -/
theorem exploreR_spec_of_not_exhausted {fuel : ℕ} (hex : (exploreX succ fuel).exhausted = false) :
    (exploreX succ fuel).seen.Nodup ∧
      (∀ c, c ∈ (exploreX succ fuel).seen ↔ ReflTransGen St Config.init c) ∧
      (exploreX succ fuel).reported.Nodup ∧
      (∀ c, c ∈ (exploreX succ fuel).reported ↔ ReflTransGen St Config.init c ∧ term c) := by
  obtain ⟨L, hL⟩ := dfsR_spec hS hR fuel Config.init { fuel := fuel } .refl hex
  have hseen : (exploreX succ fuel).seen = L := by simpa [exploreX] using hL.seen
  have hrep : (exploreX succ fuel).reported = L.filter (termX succ) := by
    simpa [exploreX] using hL.reported
  refine ⟨hseen ▸ hL.nodup, fun c => hseen ▸ hL.mem c, hrep ▸ hL.nodup.filter _, fun c => ?_⟩
  rw [hrep, List.mem_filter, hL.mem]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (hS c h1).1.mp (Option.isNone_iff_eq_none.mp h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Option.isNone_iff_eq_none.mpr ((hS c h1).1.mpr h2)⟩

end SpecR

section Spec

variable (hS : SuccSpec M tie P succ) (hT : TieQ9 M tie) {k : ℕ} (hb : P.Bounded k)
include hS hT hb

theorem dfsFoldX_spec {n : ℕ}
    (ih : ∀ (c : Config Q) (r : ResultX Q), ReachX M tie P c →
      (dfsX succ n c r).exhausted = false →
      ∃ L, CoversX succ r (dfsX succ n c r) (ReflTransGen (StepX M tie P) c) L)
    {c : Config Q} (hcR : ReachX M tie P c) :
    ∀ (l : List (Config Q)) (r : ResultX Q), (∀ a ∈ l, StepX M tie P c a) → l.Nodup →
      (dfsFoldX succ n l r).exhausted = false →
      ∃ L, CoversX succ r (dfsFoldX succ n l r)
        (fun x => ∃ a ∈ l, ReflTransGen (StepX M tie P) a x) L :=
  dfsFoldR_spec hS (searchR_X hT hb) ih hcR

/-- **`dfsX_spec`** (Must's `dfs_spec`): a call from a reachable configuration `c` that does not
report exhaustion visits exactly the configurations reachable from `c`, each once, and reports
exactly the terminal ones among them, in visiting order. -/
theorem dfsX_spec :
    ∀ (n : ℕ) (c : Config Q) (r : ResultX Q), ReachX M tie P c →
      (dfsX succ n c r).exhausted = false →
      ∃ L, CoversX succ r (dfsX succ n c r) (ReflTransGen (StepX M tie P) c) L :=
  dfsR_spec hS (searchR_X hT hb)

/-- Must's `card_descF`. -/
theorem card_descFX (U : Finset (Config Q)) (hU : ∀ x, ReachX M tie P x → x ∈ U) {c : Config Q}
    (hcR : ReachX M tie P c) {l : List (Config Q)} (hs : succ c = some l) :
    (descFX U (StepX M tie P) c).card =
      1 + (l.map fun a => (descFX U (StepX M tie P) a).card).sum :=
  card_descFR hS (searchR_X hT hb) U hU hcR hs

/-- Must's `dfsFold_fuel`. -/
theorem dfsFoldX_fuel (U : Finset (Config Q)) (hU : ∀ x, ReachX M tie P x → x ∈ U) {n : ℕ}
    (ih : ∀ (c : Config Q) (r : ResultX Q), ReachX M tie P c →
      r.exhausted = false → (descFX U (StepX M tie P) c).card ≤ n →
      (descFX U (StepX M tie P) c).card ≤ r.fuel →
      (dfsX succ n c r).exhausted = false)
    {c : Config Q} (hcR : ReachX M tie P c) :
    ∀ (l : List (Config Q)) (r : ResultX Q), (∀ a ∈ l, StepX M tie P c a) →
      r.exhausted = false → (∀ a ∈ l, (descFX U (StepX M tie P) a).card ≤ n) →
      (l.map fun a => (descFX U (StepX M tie P) a).card).sum ≤ r.fuel →
      (dfsFoldX succ n l r).exhausted = false :=
  dfsFoldR_fuel hS (searchR_X hT hb) U hU ih hcR

/-- **Fuel** (Must's `dfs_fuel`): a call from a reachable configuration with depth bound and
fuel at least the number of its descendants does not exhaust. -/
theorem dfsX_fuel (U : Finset (Config Q)) (hU : ∀ x, ReachX M tie P x → x ∈ U) :
    ∀ (n : ℕ) (c : Config Q) (r : ResultX Q), ReachX M tie P c →
      r.exhausted = false → (descFX U (StepX M tie P) c).card ≤ n →
      (descFX U (StepX M tie P) c).card ≤ r.fuel →
      (dfsX succ n c r).exhausted = false :=
  dfsR_fuel hS (searchR_X hT hb) U hU

/-- **Termination with explicit fuel** (Must's `explore_not_exhausted`). -/
theorem exploreX_not_exhausted {fuel : ℕ} (hfuel : {c | ReachX M tie P c}.ncard ≤ fuel) :
    (exploreX succ fuel).exhausted = false :=
  exploreR_not_exhausted hS (searchR_X hT hb) (reachX_finite hT hb) hfuel

/-- **`exploreX_spec`, conditional form** (Must's `exploreM_spec_of_not_exhausted`). -/
theorem exploreX_spec_of_not_exhausted {fuel : ℕ} (hex : (exploreX succ fuel).exhausted = false) :
    ((exploreX succ fuel).reported.map Config.G).Nodup ∧
      (∀ G, G ∈ (exploreX succ fuel).reported.map Config.G ↔ M.Sem P G) ∧
      ((exploreX succ fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreX succ fuel).seen ↔ ReachX M tie P c) ∧
      (∀ c, c ∈ (exploreX succ fuel).reported ↔ ReachX M tie P c ∧ M.nextP P c.G = none) := by
  obtain ⟨hsn, hsm, hrn, hrm⟩ := exploreR_spec_of_not_exhausted hS (searchR_X hT hb) hex
  have hinj : ∀ x, ReachX M tie P x → ∀ y, ReachX M tie P y → x.G = y.G → x = y :=
    fun x hx y hy h => ReachX.eq_of_abs_eq hT hb hx hy h
  refine ⟨hrn.map_on fun x hx y hy h => hinj x ((hrm x).mp hx).1 y ((hrm y).mp hy).1 h,
    fun G => ?_, hsn.map_on fun x hx y hy h => hinj x ((hsm x).mp hx) y ((hsm y).mp hy) h, hsm,
    hrm⟩
  rw [List.mem_map, ← reported_iff_semX hT hb]
  constructor
  · rintro ⟨c, hc', rfl⟩
    exact ⟨c, ((hrm c).mp hc').1, ((hrm c).mp hc').2, rfl⟩
  · rintro ⟨c, h1, h2, rfl⟩
    exact ⟨c, (hrm c).mpr ⟨h1, h2⟩, rfl⟩

/-- **`exploreX_spec`** (Must's `exploreM_spec`): with a fuel of at least the number
of reachable configurations the explorer completes its search, reports pairwise distinct graphs,
exactly the members of `M.Sem P`, and visits every reachable configuration once, with pairwise
distinct graphs. -/
theorem exploreX_spec {fuel : ℕ} (hfuel : {c | ReachX M tie P c}.ncard ≤ fuel) :
    (exploreX succ fuel).exhausted = false ∧
      ((exploreX succ fuel).reported.map Config.G).Nodup ∧
      (∀ G, G ∈ (exploreX succ fuel).reported.map Config.G ↔ M.Sem P G) ∧
      ((exploreX succ fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreX succ fuel).seen ↔ ReachX M tie P c) :=
  have hex := exploreX_not_exhausted hS hT hb hfuel
  have h := exploreX_spec_of_not_exhausted hS hT hb hex
  ⟨hex, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end Spec

/-- Must's `dfs_sound`, for a search `St`: visited configurations are reachable and reported
ones are terminal. -/
def SoundR (St : Config Q → Config Q → Prop) (term : Config Q → Prop) (r : ResultX Q) : Prop :=
  (∀ x ∈ r.seen, ReflTransGen St Config.init x) ∧
    ∀ x ∈ r.reported, ReflTransGen St Config.init x ∧ term x

theorem dfsR_sound {St : Config Q → Config Q → Prop} {term : Config Q → Prop}
    (hS : SuccSpecR St term succ) :
    ∀ (n : ℕ) (c : Config Q) (r : ResultX Q), ReflTransGen St Config.init c → SoundR St term r →
      SoundR St term (dfsX succ n c r)
  | 0, _, r, _, h => h
  | n + 1, c, r, hcR, h => by
    have hv : SoundR St term (visitX r c) := by
      refine ⟨fun x hx => ?_, h.2⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact h.1 x hx
      · rw [List.mem_singleton.mp hx]
        exact hcR
    have hf : ∀ (l : List (Config Q)) (r : ResultX Q), (∀ a ∈ l, ReflTransGen St Config.init a) →
        SoundR St term r → SoundR St term (dfsFoldX succ n l r) := by
      intro l
      induction l with
      | nil => exact fun r _ h => h
      | cons a l ihl =>
        intro r hl h
        exact ihl _ (fun b hb' => hl b (.tail _ hb')) (dfsR_sound hS n a r (hl a (.head _)) h)
    rw [dfsX_succ]
    split_ifs
    · exact h
    rcases hs : succ c with _ | l
    · refine ⟨hv.1, fun x hx => ?_⟩
      rcases List.mem_append.mp hx with hx | hx
      · exact h.2 x hx
      · rw [List.mem_singleton.mp hx]
        exact ⟨hcR, (hS c hcR).1.mp hs⟩
    rcases l with _ | ⟨a, l⟩
    · exact hv
    obtain ⟨-, hmem⟩ := (hS c hcR).2 _ hs
    exact hf _ _ (fun b hb' => ReflTransGen.tail hcR ((hmem b).mp hb')) hv

/-- Soundness of the explorer for every fuel, for a search `St`. -/
theorem exploreR_sound {St : Config Q → Config Q → Prop} {term : Config Q → Prop}
    (hS : SuccSpecR St term succ) {fuel : ℕ} : SoundR St term (exploreX succ fuel) :=
  dfsR_sound hS fuel Config.init { fuel := fuel } .refl ⟨by simp, by simp⟩

/-- Must's `dfs_sound`: for every fuel, visited configurations are reachable and reported ones
have no next event. -/
def SoundRX (M : Model Q) (tie : Tie Q) (P : Program Q) (r : ResultX Q) : Prop :=
  (∀ x ∈ r.seen, ReachX M tie P x) ∧ ∀ x ∈ r.reported, ReachX M tie P x ∧ M.nextP P x.G = none

theorem dfsX_sound (hS : SuccSpec M tie P succ) :
    ∀ (n : ℕ) (c : Config Q) (r : ResultX Q), ReachX M tie P c → SoundRX M tie P r →
      SoundRX M tie P (dfsX succ n c r) :=
  dfsR_sound (St := StepX M tie P) (term := fun c => M.nextP P c.G = none) hS

/-- Soundness of the explorer for every fuel (Must's `explore_sound`). -/
theorem exploreX_sound (hS : SuccSpec M tie P succ) {fuel : ℕ} :
    (∀ x ∈ (exploreX succ fuel).seen, ReachX M tie P x) ∧
      ∀ x ∈ (exploreX succ fuel).reported, M.Sem P x.G := by
  have h := exploreR_sound (St := StepX M tie P) (term := fun c => M.nextP P c.G = none) hS
    (fuel := fuel)
  exact ⟨h.1, fun x hx => reported_mem_semX (h.2 x hx).1 (h.2 x hx).2⟩

/-! ### With the branch enumeration; `Model.sc` with the three ties -/

/-- `exploreX_spec` for the branch enumeration `succX`. -/
theorem exploreX_spec_succX (hT : TieQ9 M tie) {k : ℕ} (hb : P.Bounded k) {fuel : ℕ}
    (hfuel : {c | ReachX M tie P c}.ncard ≤ fuel) :
    (exploreX (succX M tie P) fuel).exhausted = false ∧
      ((exploreX (succX M tie P) fuel).reported.map Config.G).Nodup ∧
      (∀ G, G ∈ (exploreX (succX M tie P) fuel).reported.map Config.G ↔ M.Sem P G) ∧
      ((exploreX (succX M tie P) fuel).seen.map Config.G).Nodup ∧
      (∀ c, c ∈ (exploreX (succX M tie P) fuel).seen ↔ ReachX M tie P c) :=
  exploreX_spec succX_spec hT hb hfuel

/-- `exploreX_spec` for `Model.sc` with a selection `T` (least, greatest, ctx): only
`P.Bounded k` remains. -/
theorem exploreX_spec_sc (T : Sel Q) {k : ℕ} (hb : P.Bounded k) {fuel : ℕ}
    (hfuel : {c | ReachX Model.sc (tieOf Model.sc T) P c}.ncard ≤ fuel) :
    let R := exploreX (succX Model.sc (tieOf Model.sc T) P) fuel
    R.exhausted = false ∧ (R.reported.map Config.G).Nodup ∧
      (∀ G, G ∈ R.reported.map Config.G ↔ Model.sc.Sem P G) ∧ (R.seen.map Config.G).Nodup ∧
      (∀ c, c ∈ R.seen ↔ ReachX Model.sc (tieOf Model.sc T) P c) :=
  exploreX_spec_succX (tieQ9_tieOf _ T) hb hfuel

/-- The fuel bound is finite: the reachable set is finite, so `ncard` is its size. -/
theorem exists_fuel (hT : TieQ9 M tie) {k : ℕ} (hb : P.Bounded k) :
    ∃ fuel, (exploreX (succX M tie P) fuel).exhausted = false :=
  ⟨_, exploreX_not_exhausted succX_spec hT hb le_rfl⟩

end Mixed.Pf

#print axioms Mixed.Pf.mem_cands
#print axioms Mixed.Pf.succX_spec
#print axioms Mixed.Pf.dfsR_spec
#print axioms Mixed.Pf.exploreR_spec_of_not_exhausted
#print axioms Mixed.Pf.exploreR_sound
#print axioms Mixed.Pf.dfsX_spec
#print axioms Mixed.Pf.card_descFX
#print axioms Mixed.Pf.dfsX_fuel
#print axioms Mixed.Pf.exploreX_not_exhausted
#print axioms Mixed.Pf.exploreX_spec_of_not_exhausted
#print axioms Mixed.Pf.exploreX_spec
#print axioms Mixed.Pf.exploreX_sound
#print axioms Mixed.Pf.exploreX_spec_succX
#print axioms Mixed.Pf.exploreX_spec_sc
#print axioms Mixed.Pf.exists_fuel
