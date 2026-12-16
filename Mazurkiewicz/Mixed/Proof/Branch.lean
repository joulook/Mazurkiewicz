import Mazurkiewicz.Mixed.Proof.Forcing

/-!
# Mixed: one step is one branch; finiteness and termination (Must's `Branch.lean`)

* `BranchStepN M tie next`: the branches of the search `StepN M tie next` for a scheduler `next`
  (`stepN_iff_branch`); `BranchStep M tie P` is the instance for a model and `nextP`
  (`branchStep_iff_N`).
* `StepN.branch_inj`, for every scheduler with `SchedSel`, and its instance
  `StepX.branch_inj` (Must's `StepM.branch_inj`): on a configuration with `Inv`, two enabled
  branches (`nr` with sources and outcome, `nrW` with the write position, `revS` with the
  revisited receive, `revW` with the revisited read and the write position) with the same
  successor are the same branch.
* `StepSeqN.of_reflTransGen`; `StepX.desc_disjoint` (Must's): the descendants of two different successors of a reachable
  configuration are disjoint.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : Model Q} {P : Program Q} {tie : Tie Q}

/-- A branch of the mixed Algorithm 1 at a configuration. -/
inductive Branch (Q : Type)
  /-- a non-revisit addition of a non-write -/
  | nr (e : Ev Q) (src : Option (Src Q)) (msrc : Option (MSrc Q)) (out : Option Val)
  /-- a non-revisit addition of a write at a `co` position -/
  | nrW (e : Ev Q) (wp : MSrc Q)
  /-- the revisit of the receive `r` by the send `e` -/
  | revS (e r : Ev Q)
  /-- the revisit of the read `r` by the write `e`, placed at `wp` -/
  | revW (e r : Ev Q) (wp : MSrc Q)

/-- The branch `b` is enabled at `c` and leads to `d`. -/
def BranchStep (M : Model Q) (tie : Tie Q) (P : Program Q) (c : Config Q) :
    Branch Q → Config Q → Prop
  | .nr e src msrc out, d => NrAdd M P c.G e src msrc out ∧ d = c.add e src msrc out
  | .nrW e wp, d => ∃ x, M.nextP P c.G = some e ∧ e.IsWriteOf x ∧ ValidPos c.G x wp ∧
      M.cons (c.G.addAt e wp) ∧ d = c.addAt e wp
  | .revS e r, d => M.nextP P c.G = some e ∧ e.IsSend ∧
      RevGuard tie (c.add e none none none) r e ∧
      M.cons ((c.add e none none none).revisitCfgS r e).G ∧
      d = (c.add e none none none).revisitCfgS r e
  | .revW e r wp, d => ∃ x, M.nextP P c.G = some e ∧ e.IsWriteOf x ∧
      RevGuard tie (c.add e none none none) r e ∧
      ValidPos ((c.add e none none none).G.remove (insert e ((c.add e none none none).del r e)))
        x wp ∧
      M.cons ((c.add e none none none).revisitCfgW r e wp).G ∧
      d = (c.add e none none none).revisitCfgW r e wp

/-- The branch `b` of the search with the scheduler `next` is enabled at `c` and leads to `d`. -/
def BranchStepN (N : ModelX Q) (tie : Tie Q) (next : Graph Q → Option (Ev Q)) (c : Config Q) :
    Branch Q → Config Q → Prop
  | .nr e src msrc out, d => NrAddN N next c.G e src msrc out ∧ d = c.add e src msrc out
  | .nrW e wp, d => ∃ x, next c.G = some e ∧ e.IsWriteOf x ∧ ValidPos c.G x wp ∧
      N.cons (c.G.addAt e wp) ∧ d = c.addAt e wp
  | .revS e r, d => next c.G = some e ∧ e.IsSend ∧
      RevGuard tie (c.add e none none none) r e ∧
      N.cons ((c.add e none none none).revisitCfgS r e).G ∧
      d = (c.add e none none none).revisitCfgS r e
  | .revW e r wp, d => ∃ x, next c.G = some e ∧ e.IsWriteOf x ∧
      RevGuard tie (c.add e none none none) r e ∧
      ValidPos ((c.add e none none none).G.remove (insert e ((c.add e none none none).del r e)))
        x wp ∧
      N.cons ((c.add e none none none).revisitCfgW r e wp).G ∧
      d = (c.add e none none none).revisitCfgW r e wp

theorem branchStep_iff_N {c d : Config Q} {b : Branch Q} :
    BranchStep M tie P c b d ↔ BranchStepN M.toModelX tie (M.nextP P) c b d := by
  cases b <;> exact Iff.rfl

section Sched

variable {N : ModelX Q} {pend : Graph Q → Ev Q → Prop} {sch : Graph Q → Option (Ev Q)}

/-- The `StepN` edges are exactly the enabled branches. -/
theorem stepN_iff_branch {c d : Config Q} :
    StepN N tie sch c d ↔ ∃ b, BranchStepN N tie sch c b d := by
  constructor
  · intro h
    cases h with
    | nr h => exact ⟨.nr _ _ _ _, h, rfl⟩
    | nrW h1 h2 h3 h4 => exact ⟨.nrW _ _, _, h1, h2, h3, h4, rfl⟩
    | revS h1 h2 h3 h4 => exact ⟨.revS _ _, h1, h2, h3, h4, rfl⟩
    | revW h1 h2 h3 h4 h5 => exact ⟨.revW _ _ _, _, h1, h2, h3, h4, h5, rfl⟩
  · rintro ⟨_ | _ | _ | _, h⟩
    · obtain ⟨h, rfl⟩ := h
      exact .nr h
    · obtain ⟨x, h1, h2, h3, h4, rfl⟩ := h
      exact .nrW h1 h2 h3 h4
    · obtain ⟨h1, h2, h3, h4, rfl⟩ := h
      exact .revS h1 h2 h3 h4
    · obtain ⟨x, h1, h2, h3, h4, h5, rfl⟩ := h
      exact .revW h1 h2 h3 h4 h5

end Sched

/-- The `StepX` edges are exactly the enabled branches. -/
theorem stepX_iff_branch {c d : Config Q} :
    StepX M tie P c d ↔ ∃ b, BranchStep M tie P c b d :=
  stepN_iff_branch.trans (exists_congr fun _ => branchStep_iff_N.symm)

theorem NrAddN.not_isWrite {N : ModelX Q} {next : Graph Q → Option (Ev Q)} {G : Graph Q}
    {e : Ev Q} {src : Option (Src Q)} {msrc : Option (MSrc Q)} {out : Option Val}
    (h : NrAddN N next G e src msrc out) : ¬ e.IsWrite := by
  intro hW
  rcases h.2 with ⟨v, hN, -⟩ | ⟨hR, -⟩ | ⟨x, hx, -⟩ | ⟨hS, -⟩ | ⟨hL, -⟩
  · exact hW.not_isND hN
  · exact hW.not_isRecv hR
  · exact hx.not_isWrite hW
  · exact hW.not_isSend hS
  · exact hW.not_isLoc hL

theorem NrAdd.not_isWrite {G : Graph Q} {e : Ev Q} {src : Option (Src Q)}
    {msrc : Option (MSrc Q)} {out : Option Val} (h : NrAdd M P G e src msrc out) :
    ¬ e.IsWrite :=
  NrAddN.not_isWrite h

/-- After a non-revisit addition of `e`, nothing reads `e` (for every `ModelX`). -/
theorem Config.AddLike.no_readN {N : ModelX Q} {c d : Config Q} {e : Ev Q} (hc : c.InvE N P)
    (hA : AddLike c d e) (hd : d.G.Wf) :
    ∀ y, d.G.rf y ≠ some (.snd e) ∧ d.G.mrf y ≠ some (.w e) := by
  intro y
  by_cases hye : y = e
  · subst hye
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (hd.reads_kind (Or.inl h)).2.2.2.2 rfl
    · exact (hd.reads_kind (Or.inr h)).2.2.2.2 rfl
  · obtain ⟨h1, h2, -⟩ := hA.src y hye
    refine ⟨fun h => hA.nmem ?_, fun h => hA.nmem ?_⟩
    · rw [h1] at h
      exact hc.wf.rf_mem _ _ h
    · rw [h2] at h
      exact (hc.wf.mrf_mem _ _ h).1

/-- After a non-revisit addition of `e`, nothing reads `e`. -/
theorem Config.AddLike.no_read {c d : Config Q} {e : Ev Q} (hc : c.Inv M P) (hA : AddLike c d e)
    (hd : d.G.Wf) : ∀ y, d.G.rf y ≠ some (.snd e) ∧ d.G.mrf y ≠ some (.w e) :=
  hA.no_readN hc hd

/-- In the successor of a revisit of `r` by `e`, `r` is the only reader of `e`. -/
theorem Config.RevShape.reader_eq {H d : Config Q} {r e y : Ev Q} (hR : RevShape H r e d)
    (hread : ∀ r', H.G.rf r' ≠ some (.snd e) ∧ H.G.mrf r' ≠ some (.w e)) (hd : d.G.Wf)
    (hy : d.G.rf y = some (.snd e) ∨ d.G.mrf y = some (.w e)) : y = r := by
  by_contra hne
  have hyd := (hd.reads_kind hy).2.1
  obtain ⟨h1, h2⟩ := hR.src y hyd hne
  rcases hy with hy | hy
  · rw [h1] at hy
    exact (hread y).1 hy
  · rw [h2] at hy
    exact (hread y).2 hy

theorem Config.RevShape.reads {H d : Config Q} {r e : Ev Q} (hR : RevShape H r e d) :
    d.G.rf r = some (.snd e) ∨ d.G.mrf r = some (.w e) := by
  rcases hR.rd with ⟨-, h⟩ | ⟨-, h⟩
  exacts [Or.inl h, Or.inr h]

/-- The `co` of a write-revisit successor at the location of the write. -/
theorem revisitCfgW_co {H : Config Q} {r e : Ev Q} {x : Loc} {wp : MSrc Q} (hW : e.IsWriteOf x) :
    (H.revisitCfgW r e wp).G.co x = placeAfter ((keptG H r e).co x) e wp := by
  show (if e.IsWriteOf x then _ else _) = _
  rw [if_pos hW]
  rfl

/-- The event added by a branch. -/
def Branch.ev : Branch Q → Ev Q
  | .nr e _ _ _ => e
  | .nrW e _ => e
  | .revS e _ => e
  | .revW e _ _ => e

section Sched

variable {N : ModelX Q} {pend : Graph Q → Ev Q → Prop} {sch : Graph Q → Option (Ev Q)}

theorem BranchStepN.next {c d : Config Q} {b : Branch Q} (h : BranchStepN N tie sch c b d) :
    sch c.G = some b.ev := by
  rcases b with ⟨e, s, m, o⟩ | ⟨e, wp⟩ | ⟨e, r⟩ | ⟨e, r, wp⟩
  · exact h.1.1
  · exact h.choose_spec.1
  · exact h.1
  · exact h.choose_spec.1

/-- The shape of a branch of a search with `SchedSel`: an addition of `b.ev`, or a revisit by
`b.ev` of `r`. The guard graph is used through its structural invariant (`guard_invS`). -/
theorem BranchStepN.shape (hS : SchedSel N P pend sch) {c d : Config Q} {b : Branch Q}
    (hc : c.InvE N P) (h : BranchStepN N tie sch c b d) :
    ((∃ e s m o, b = .nr e s m o) ∨ (∃ e wp, b = .nrW e wp)) ∧ AddLike c d b.ev ∨
      ∃ r, ((∃ e, b = .revS e r) ∨ (∃ e wp, b = .revW e r wp)) ∧
        RevShape (c.add b.ev none none none) r b.ev d ∧
        (∀ r', (c.add b.ev none none none).G.rf r' ≠ some (.snd b.ev) ∧
          (c.add b.ev none none none).G.mrf r' ≠ some (.w b.ev)) := by
  rcases b with ⟨e, s, m, o⟩ | ⟨e, wp⟩ | ⟨e, r⟩ | ⟨e, r, wp⟩
  · obtain ⟨hn, rfl⟩ := h
    exact Or.inl ⟨Or.inl ⟨_, _, _, _, rfl⟩, addLike_addN hS hc hn.1 s m o⟩
  · obtain ⟨x, hn, -, -, -, rfl⟩ := h
    exact Or.inl ⟨Or.inr ⟨_, _, rfl⟩, addLike_addAtN hS hc hn wp⟩
  · obtain ⟨hn, hSe, hg, -, rfl⟩ := h
    have ht := (hS.nextEv_of_next hn).1
    have hH := invS_iff.mp (guard_invS hc ht (Or.inl hSe)).1
    exact Or.inr ⟨r, Or.inl ⟨_, rfl⟩, revShapeS hH hg hSe, (add_facts hc ht).2.1⟩
  · obtain ⟨x, hn, hx, hg, -, -, rfl⟩ := h
    have ht := (hS.nextEv_of_next hn).1
    have hH := invS_iff.mp (guard_invS hc ht (Or.inr hx.isWrite)).1
    obtain ⟨h1, h2, -⟩ := add_facts hc ht
    exact Or.inr ⟨r, Or.inr ⟨_, _, rfl⟩, revShapeW hH hg hx h1 wp, h2⟩

/-- **Branch injectivity** for a search with `SchedSel`: on a configuration with `InvE`, two
enabled branches with the same successor are the same branch. -/
theorem StepN.branch_inj (hS : SchedSel N P pend sch) {c d : Config Q} {b₁ b₂ : Branch Q}
    (hc : c.InvE N P) (h₁ : BranchStepN N tie sch c b₁ d) (h₂ : BranchStepN N tie sch c b₂ d) :
    b₁ = b₂ := by
  have hd : d.InvE N P := StepN.invE hS (stepN_iff_branch.mpr ⟨_, h₁⟩) hc
  have hev : b₁.ev = b₂.ev := Option.some.inj (h₁.next.symm.trans h₂.next)
  -- an addition and a revisit never give the same successor
  have mixed : ∀ {b b' : Branch Q}, BranchStepN N tie sch c b d →
      BranchStepN N tie sch c b' d →
      b.ev = b'.ev → AddLike c d b.ev → ∀ r, RevShape (c.add b'.ev none none none) r b'.ev d →
      False := by
    intro b b' _ _ he hA r hR
    have hnr := hA.no_readN hc hd.wf
    rw [he] at hnr
    rcases hR.reads with h | h
    · exact (hnr r).1 h
    · exact (hnr r).2 h
  rcases h₁.shape hS hc with ⟨hk₁, hA₁⟩ | ⟨r₁, hk₁, hR₁, hread₁⟩ <;>
    rcases h₂.shape hS hc with ⟨hk₂, hA₂⟩ | ⟨r₂, hk₂, hR₂, hread₂⟩
  · -- two additions
    rcases hk₁ with ⟨e₁, s₁, m₁, o₁, rfl⟩ | ⟨e₁, wp₁, rfl⟩ <;>
      rcases hk₂ with ⟨e₂, s₂, m₂, o₂, rfl⟩ | ⟨e₂, wp₂, rfl⟩
    · obtain ⟨n₁, rfl⟩ := h₁
      obtain ⟨n₂, h⟩ := h₂
      have he : e₁ = e₂ := hev
      subst he
      have hrf := congrArg (fun d : Config Q => d.G.rf e₁) h
      have hmrf := congrArg (fun d : Config Q => d.G.mrf e₁) h
      have hnd := congrArg (fun d : Config Q => d.G.nd e₁) h
      simp only [Config.add, Graph.add, Function.update_self] at hrf hmrf hnd
      rw [hrf, hmrf, hnd]
    · exfalso
      obtain ⟨n₁, -⟩ := h₁
      obtain ⟨x, -, hx, -⟩ := h₂
      have he : e₁ = e₂ := hev
      exact n₁.not_isWrite (he ▸ hx.isWrite)
    · exfalso
      obtain ⟨x, -, hx, -⟩ := h₁
      obtain ⟨n₂, -⟩ := h₂
      have he : e₁ = e₂ := hev
      exact n₂.not_isWrite (he ▸ hx.isWrite)
    · obtain ⟨x, -, hx, hv, -, rfl⟩ := h₁
      obtain ⟨x', -, hx', hv', -, h⟩ := h₂
      have he : e₁ = e₂ := hev
      subst he
      have hxx : x' = x := hx'.loc_eq hx
      subst hxx
      have hG := congrArg Config.G h
      rw [addAt_pos_unique hc.wf hA₁.nmem hx hv hv' hG]
  · exact (mixed h₁ h₂ hev hA₁ r₂ hR₂).elim
  · exact (mixed h₂ h₁ hev.symm hA₂ r₁ hR₁).elim
  · -- two revisits
    have hd' : d.G.Wf := hd.wf
    have hr : r₂ = r₁ := by
      rw [← hev] at hR₂
      exact hR₁.reader_eq hread₁ hd' hR₂.reads
    subst hr
    rcases hk₁ with ⟨e₁, rfl⟩ | ⟨e₁, wp₁, rfl⟩ <;>
      rcases hk₂ with ⟨e₂, rfl⟩ | ⟨e₂, wp₂, rfl⟩
    · have he : e₁ = e₂ := hev
      rw [he]
    · exfalso
      obtain ⟨-, hS, -⟩ := h₁
      obtain ⟨x, -, hx, -⟩ := h₂
      have he : e₁ = e₂ := hev
      exact hx.isWrite.not_isSend (he ▸ hS)
    · exfalso
      obtain ⟨x, -, hx, -⟩ := h₁
      obtain ⟨-, hS, -⟩ := h₂
      have he : e₁ = e₂ := hev
      exact hx.isWrite.not_isSend (he ▸ hS)
    · obtain ⟨x, -, hx, -, hv, -, rfl⟩ := h₁
      obtain ⟨x', -, hx', -, hv', -, h⟩ := h₂
      have he : e₁ = e₂ := hev
      subst he
      have hxx : x' = x := hx'.loc_eq hx
      subst hxx
      have hco := congrArg (fun d : Config Q => d.G.co x') h
      rw [revisitCfgW_co hx, revisitCfgW_co hx] at hco
      have hwp : wp₁ = wp₂ :=
        PosAgree.unique (keptG_not_mem_co x') ⟨by cases wp₁ <;> exact hv, rfl⟩
          ⟨by cases wp₂ <;> exact hv', hco.symm⟩
      rw [hwp]

/-- A chain of steps as a step sequence. -/
theorem StepSeqN.of_reflTransGen {a b : Config Q} (h : ReflTransGen (StepN N tie sch) a b) :
    ∃ S, StepSeqN N tie sch a S b := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .nil _⟩
  | head hs _ ih =>
    obtain ⟨S, hS⟩ := ih
    exact ⟨_, .cons hs hS⟩

end Sched

theorem BranchStep.next {c d : Config Q} {b : Branch Q} (h : BranchStep M tie P c b d) :
    M.nextP P c.G = some b.ev :=
  (branchStep_iff_N.mp h).next

/-- The shape of a branch: an addition of `b.ev`, or a revisit by `b.ev` of `r`. -/
theorem BranchStep.shape {c d : Config Q} {b : Branch Q} (hc : c.Inv M P)
    (h : BranchStep M tie P c b d) :
    ((∃ e s m o, b = .nr e s m o) ∨ (∃ e wp, b = .nrW e wp)) ∧ AddLike c d b.ev ∨
      ∃ r, ((∃ e, b = .revS e r) ∨ (∃ e wp, b = .revW e r wp)) ∧
        RevShape (c.add b.ev none none none) r b.ev d ∧
        (∀ r', (c.add b.ev none none none).G.rf r' ≠ some (.snd b.ev) ∧
          (c.add b.ev none none none).G.mrf r' ≠ some (.w b.ev)) :=
  (branchStep_iff_N.mp h).shape (schedSel_nextP M.toModelX P) hc

/-- **Branch injectivity** (Must's `StepM.branch_inj`), mixed: on a configuration with `Inv`, two
enabled branches with the same successor are the same branch. -/
theorem StepX.branch_inj {c d : Config Q} {b₁ b₂ : Branch Q} (hc : c.Inv M P)
    (h₁ : BranchStep M tie P c b₁ d) (h₂ : BranchStep M tie P c b₂ d) : b₁ = b₂ :=
  StepN.branch_inj (schedSel_nextP M.toModelX P) hc (branchStep_iff_N.mp h₁)
    (branchStep_iff_N.mp h₂)

theorem StepSeq.of_reflTransGen {a b : Config Q} (h : ReflTransGen (StepX M tie P) a b) :
    ∃ S, StepSeq M tie P a S b :=
  StepSeqN.of_reflTransGen h

/-- The descendants of two successors of a reachable configuration are disjoint unless the
successors are equal (Must's `StepM.desc_disjoint`). -/
theorem StepX.desc_disjoint (hT : TieQ9 M tie) {n : ℕ} (hb : P.Bounded n)
    {c d₁ d₂ x : Config Q} (hc : ReachX M tie P c) (h₁ : StepX M tie P c d₁)
    (h₂ : StepX M tie P c d₂) (hx₁ : ReflTransGen (StepX M tie P) d₁ x)
    (hx₂ : ReflTransGen (StepX M tie P) d₂ x) : d₁ = d₂ := by
  obtain ⟨S, hS⟩ := hc.exists_stepSeq
  obtain ⟨S₁, hS₁⟩ := StepSeq.of_reflTransGen hx₁
  obtain ⟨S₂, hS₂⟩ := StepSeq.of_reflTransGen hx₂
  have h := List.append_cancel_left
    (stepSeq_uniqueX hT hb (hS.append (.cons h₁ hS₁)) (hS.append (.cons h₂ hS₂)))
  exact (List.cons.inj h).1

end Mixed.Pf

#print axioms Mixed.Pf.StepN.branch_inj
#print axioms Mixed.Pf.StepX.branch_inj
#print axioms Mixed.Pf.StepX.desc_disjoint
