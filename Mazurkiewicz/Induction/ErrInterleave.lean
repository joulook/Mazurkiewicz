import Mazurkiewicz.Induction.ErrProp

/-!
# The interleaving semantics with the error row

`induction-popl`, `concepts.tex`, for simple programs (read, write and error
actions).

Paper items covered.

* def:state (`concepts.tex:170`), for sequential programs with error actions:
  `SFutEq`, `SSt`, `SSt.act`, `SSt.app`.
* def:op (`concepts.tex:323`): `SConf`, `sconf₀`, `sconf` (`h(G)`), `SOpStep`
  with the rows write, read and error (`v = ⊥`, `μ' = μ`), `SOpReach`.
* prop:bisim (`concepts.tex:345`), the parts needed, not the proposition:
  `sconf_init`, `sOpStep_of_mstep` (a maximal step of a read or write),
  `sOpStep_of_err` (the error row), and `exists_execESC_of_sOpStep`, which is
  weaker than prop:bisim (2): it gives an execution `E'` with `h(E') = c'`,
  and does not say that `E'` extends `E` by one maximal step.
* cor:op (`concepts.tex:376`): (1) `sconf_reach`; (2) `safeE_badErr_iff_sOpReach`,
  as printed (no markers, no encoding); (3) `sOpReach_finite`.

Differences from the paper.

1. Programs. Simple programs only (`SProgram`: read, write, error). sec:sc
   also has the rows `ndet` and `block`; `Program` and `SProgram` have no such
   actions.
2. Graphs. `Reach_SC(P)` is replaced by the consistent executions
   (`ExecESC`); no step relation is defined on `EGraph` (`ErrGraph.lean`).
   `SafeE` is defined this way; the two agree by the paper's prop:reach-exec,
   which is not formalised for `EGraph`.
3. Local states. `SSt` duplicates `St` (`States.lean`) for `SAct`, because
   `St` is fixed to `Act`. As there, no prefix-closed domain is assumed
   (decision D1), so the future classes can be finer than the paper's.
4. `Loc = Val = ℕ` (inherited from the library).
5. Errors. `SProgram.stop` forbids only the continuation by `none` after an
   error; the paper forbids every continuation after an error and also asks
   for prefix-closed domains. This allows more programs; in an execution the
   erring thread still stops after its error (other threads continue).
6. Graphs with error events. `EGraph` represents trailing error events only
   (at most one per thread, its last event), not every graph of the paper
   with read, write and error events; every execution of a simple program is
   of this kind.
7. Markers. The markers of `ErrEnc.lean` (`Markers`) reserve an infinite
   injective range, including identifiers of threads that are not listed; the
   paper reserves markers for the finitely many threads. Nothing in this file
   uses markers.
8. Executability. Effectiveness is relative to the supplied functions (as
   `Q.step`); it is not formalised here.

9. Threads. The paper fixes a finite set `Tid` (`prelim.tex:62`); here
   `Tid = ℕ` and a program lists its finitely many active threads
   (`Q.threads`). Configurations range over all of `Tid`, as `Conf` does; in
   a reachable configuration a thread that is not listed keeps the state of
   the empty trace. cor:op (3) asks "finite-state" of the listed threads only,
   as `opReach_finite` does; this is enough for the finiteness conclusion.

Not a difference: an error is the last event of its thread (def:program (i)).

Conventions. The proofs go through `plainOf Q` (`ErrProp.lean`), the program
`Q` with its error actions removed: the plain part `E.G` of an execution `E`
is an execution of `plainOf Q`, and the error events are added one thread at a
time. `EGraph.trace` appends `⊥` for an error event.
-/

namespace Trust

open Program

/-! ### Local states of sequential programs with error actions -/

/-- A sequential program with error actions. -/
abbrev SSeqProg := List (Option Val) → Option SAct

/-- Future equivalence for a sequential program with error actions (def:state). -/
def SFutEq (p : SSeqProg) (u u' : List (Option Val)) : Prop := ∀ x, p (u ++ x) = p (u' ++ x)

theorem sFutEq_equivalence (p : SSeqProg) : Equivalence (SFutEq p) where
  refl := fun _ _ => rfl
  symm := fun h x => (h x).symm
  trans := fun h₁ h₂ x => (h₁ x).trans (h₂ x)

theorem SFutEq.append {p : SSeqProg} {u u' : List (Option Val)} (h : SFutEq p u u')
    (v : List (Option Val)) : SFutEq p (u ++ v) (u' ++ v) := by
  intro x
  rw [List.append_assoc, List.append_assoc]
  exact h (v ++ x)

def sFutSetoid (p : SSeqProg) : Setoid (List (Option Val)) := ⟨SFutEq p, sFutEq_equivalence p⟩

/-- The local states `St_p` of a sequential program with error actions. -/
def SSt (p : SSeqProg) : Type := Quotient (sFutSetoid p)

namespace SSt

variable {p : SSeqProg}

/-- The class `[u]_p`. -/
def mk (p : SSeqProg) (u : List (Option Val)) : SSt p := Quotient.mk (sFutSetoid p) u

theorem mk_eq_mk {u u' : List (Option Val)} : mk p u = mk p u' ↔ SFutEq p u u' :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- `act_p`. -/
def act (s : SSt p) : Option SAct :=
  Quotient.liftOn s p (fun u u' h => by simpa using h [])

/-- `[u]_p · v`. -/
def app (s : SSt p) (v : Option Val) : SSt p :=
  Quotient.liftOn s (fun u => mk p (u ++ [v])) (fun _ _ h => mk_eq_mk.mpr (SFutEq.append h [v]))

@[simp] theorem act_mk (u : List (Option Val)) : (mk p u).act = p u := rfl

@[simp] theorem app_mk (u : List (Option Val)) (v : Option Val) :
    (mk p u).app v = mk p (u ++ [v]) := rfl

end SSt

/-! ### Configurations and transitions -/

/-- The configurations `Conf_Q` of a simple program (def:op). -/
abbrev SConf (Q : SProgram) : Type := ((t : Tid) → SSt (Q.step t)) × (Loc → Val)

/-- The initial configuration `c₀`. -/
def sconf₀ (Q : SProgram) : SConf Q := (fun t => SSt.mk (Q.step t) [], Q.mem)

/-- `h(E)`: the classes of the traces (with `⊥` for an error event) and `mem_G`. -/
noncomputable def sconf (Q : SProgram) (E : EGraph) : SConf Q :=
  (fun t => SSt.mk (Q.step t) (E.trace t), E.G.memOf)

/-- A transition `c →ᵗ c'` of def:op, with the rows write, read and error. -/
def SOpStep (Q : SProgram) (t : Tid) (c c' : SConf Q) : Prop :=
  ∃ a, (c.1 t).act = some a ∧
    match a with
    | .write x v => c' = (Function.update c.1 t ((c.1 t).app none), Function.update c.2 x v)
    | .read x => c' = (Function.update c.1 t ((c.1 t).app (some (c.2 x))), c.2)
    | .err => c' = (Function.update c.1 t ((c.1 t).app none), c.2)

/-- The configurations reachable from `c₀`. -/
def SOpReach (Q : SProgram) (c : SConf Q) : Prop :=
  Relation.ReflTransGen (fun c c' => ∃ t, SOpStep Q t c c') (sconf₀ Q) c

variable {Q : SProgram}

/-! ### Helpers -/

theorem EGraph.trace_of_not_mem {G : Graph} {S : Finset Tid} {t : Tid} (h : t ∉ S) :
    EGraph.trace ⟨G, S⟩ t = G.trace t := by
  simp [EGraph.trace, h]

theorem EGraph.trace_of_mem {G : Graph} {S : Finset Tid} {t : Tid} (h : t ∈ S) :
    EGraph.trace ⟨G, S⟩ t = G.trace t ++ [none] := by
  simp [EGraph.trace, h]

/-- The transitions are deterministic for a given thread. -/
theorem SOpStep.det {t : Tid} {c c₁ c₂ : SConf Q} (h₁ : SOpStep Q t c c₁)
    (h₂ : SOpStep Q t c c₂) : c₁ = c₂ := by
  obtain ⟨a, ha, e₁⟩ := h₁
  obtain ⟨b, hb, e₂⟩ := h₂
  rw [ha] at hb
  cases Option.some.inj hb
  cases a with
  | write x v => exact e₁.trans e₂.symm
  | read x => exact e₁.trans e₂.symm
  | err => exact e₁.trans e₂.symm

/-- An execution with error events is an execution of the plain part whose
error threads have an error as next action. -/
theorem execESC_iff_plain {E : EGraph} :
    Q.ExecESC E ↔
      ExecSC (plainOf Q) E.G ∧ ∀ t ∈ E.errs, Q.step t (E.G.trace t) = some .err := by
  constructor
  · rintro ⟨hw, ⟨hm, hev, her⟩, hc⟩
    exact ⟨⟨hw, ⟨hm, fun e he => plainOf_step_eq_some.mpr (hev e he)⟩,
      (EGraph.consE_iff E).mp hc⟩, her⟩
  · rintro ⟨⟨hw, ⟨hm, hev⟩, hc⟩, her⟩
    exact ⟨hw, ⟨hm, fun e he => plainOf_step_eq_some.mp (hev e he), her⟩,
      (EGraph.consE_iff E).mpr hc⟩

/-- The configuration after a step of `t` that appends `v` to the trace of `t`
and leaves the other traces unchanged. -/
theorem sconf_eq_update {E E' : EGraph} {t : Tid} {v : Option Val} {μ : Loc → Val}
    (htr : ∀ t', E'.trace t' = if t' = t then E.trace t ++ [v] else E.trace t')
    (hm : E'.G.memOf = μ) :
    sconf Q E' = (Function.update (sconf Q E).1 t (((sconf Q E).1 t).app v), μ) := by
  refine Prod.ext (funext fun t' => ?_) hm
  change SSt.mk (Q.step t') (E'.trace t') = _
  rw [htr t']
  by_cases htt : t' = t
  · subst htt
    simp [sconf]
  · simp [htt, sconf]

/-! ### prop:bisim, the parts needed -/

/-- prop:bisim: `h(G_init) = c₀`. -/
theorem sconf_init (Q : SProgram) : sconf Q ⟨Graph.init Q.mem, ∅⟩ = sconf₀ Q := by
  refine Prod.ext (funext fun t => ?_) (funext fun x => ?_)
  · change SSt.mk (Q.step t) (EGraph.trace ⟨Graph.init Q.mem, ∅⟩ t) = SSt.mk (Q.step t) []
    rw [EGraph.trace_of_not_mem (by simp)]
    have h0 : (Graph.init Q.mem).cnt t = 0 := by simp [Graph.cnt, Graph.init]
    unfold Graph.trace
    rw [h0]
    rfl
  · rfl

/-- prop:bisim (1), the rows read and write: a maximal step of `plainOf Q` by
a thread without an error event is a transition. -/
theorem sOpStep_of_mstep {S : Finset Tid} {G G' : Graph} {t : Tid} (ht : t ∉ S)
    (hst : MStep (plainOf Q) t G G') :
    SOpStep Q t (sconf Q ⟨G, S⟩) (sconf Q ⟨G', S⟩) := by
  obtain ⟨a, -, ha, -⟩ := hst.new_event
  have hq := plainOf_step_eq_some.mp ha
  have hact : ((sconf Q ⟨G, S⟩).1 t).act = Q.step t (G.trace t) := by
    change Q.step t (EGraph.trace ⟨G, S⟩ t) = _
    rw [EGraph.trace_of_not_mem ht]
  have htr : ∀ v : Option Val,
      (∀ t', G'.trace t' = if t' = t then G.trace t ++ [v] else G.trace t') →
      ∀ t', EGraph.trace ⟨G', S⟩ t' =
        if t' = t then EGraph.trace ⟨G, S⟩ t ++ [v] else EGraph.trace ⟨G, S⟩ t' := by
    intro v hv t'
    simp only [EGraph.trace]
    rw [hv t']
    by_cases htt : t' = t
    · subst htt
      simp [ht]
    · simp [htt]
  cases a with
  | read x =>
    exact ⟨.read x, hact.trans hq, sconf_eq_update (htr _ (hst.trace ha)) (hst.memOf ha)⟩
  | write x v =>
    exact ⟨.write x v, hact.trans hq, sconf_eq_update (htr _ (hst.trace ha)) (hst.memOf ha)⟩

/-- prop:bisim (1), the error row: adding the error event of `t` is a transition. -/
theorem sOpStep_of_err {E : EGraph} (hE : Q.ExecESC E) {t : Tid} (ht : t ∉ E.errs)
    (herr : Q.step t (E.trace t) = some .err) :
    SOpStep Q t (sconf Q E) (sconf Q ⟨E.G, insert t E.errs⟩) := by
  -- `hE` is not needed: the step is determined by `ht` and `herr`
  have _ := hE
  refine ⟨.err, herr, sconf_eq_update (fun t' => ?_) rfl⟩
  by_cases htt : t' = t
  · subst htt
    simp [EGraph.trace, ht]
  · simp [EGraph.trace, htt]

/-- Part of prop:bisim (2): every transition from `h(E)` leads to `h(E')` for
some execution `E'`. Weaker than the paper's statement: it is not said that
`E'` extends `E` by one maximal step. -/
theorem exists_execESC_of_sOpStep {E : EGraph} (hE : Q.ExecESC E) {t : Tid} {c' : SConf Q}
    (h : SOpStep Q t (sconf Q E) c') : ∃ E', Q.ExecESC E' ∧ sconf Q E' = c' := by
  obtain ⟨G, S⟩ := E
  have hP := execESC_iff_plain.mp hE
  obtain ⟨a, hact, -⟩ := id h
  have ha : Q.step t (EGraph.trace ⟨G, S⟩ t) = some a := hact
  have hte : t ∉ S := by
    intro hte
    have hs := Q.stop t _ (hP.2 t hte)
    rw [EGraph.trace_of_mem hte, hs] at ha
    cases ha
  have ha' := ha
  rw [EGraph.trace_of_not_mem hte] at ha
  cases a with
  | err =>
    refine ⟨⟨G, insert t S⟩, execESC_iff_plain.mpr ⟨hP.1, fun t' ht' => ?_⟩,
      (sOpStep_of_err hE hte ha').det h⟩
    rcases Finset.mem_insert.mp ht' with rfl | ht'
    · exact ha
    · exact hP.2 t' ht'
  | read x =>
    have hpa : (plainOf Q).step t (G.trace t) = some (.read x) := plainOf_step_eq_some.mpr ha
    have ht : t ∈ Q.threads := by
      by_contra ht
      rw [ExecSC.trace_of_not_mem (P := plainOf Q) hP.1 ht, Q.step_none t ht] at ha
      cases ha
    obtain ⟨G', hst, -⟩ := exists_mstep hP.1 ht hpa
    refine ⟨⟨G', S⟩, execESC_iff_plain.mpr ⟨hst.execSC_right, fun t' ht' => ?_⟩,
      (sOpStep_of_mstep hte hst).det h⟩
    have hne : t' ≠ t := fun h' => hte (h' ▸ ht')
    rw [hst.trace hpa t', ite_eq_right_of_eq_false _ _ (eq_false hne)]
    exact hP.2 t' ht'
  | write x v =>
    have hpa : (plainOf Q).step t (G.trace t) = some (.write x v) :=
      plainOf_step_eq_some.mpr ha
    have ht : t ∈ Q.threads := by
      by_contra ht
      rw [ExecSC.trace_of_not_mem (P := plainOf Q) hP.1 ht, Q.step_none t ht] at ha
      cases ha
    obtain ⟨G', hst, -⟩ := exists_mstep hP.1 ht hpa
    refine ⟨⟨G', S⟩, execESC_iff_plain.mpr ⟨hst.execSC_right, fun t' ht' => ?_⟩,
      (sOpStep_of_mstep hte hst).det h⟩
    have hne : t' ≠ t := fun h' => hte (h' ▸ ht')
    rw [hst.trace hpa t', ite_eq_right_of_eq_false _ _ (eq_false hne)]
    exact hP.2 t' ht'

/-! ### cor:op -/

/-- The configuration of a reachable graph of `plainOf Q`, with no error
event, is reachable. -/
theorem sOpReach_of_mreach {G : Graph} (hG : MReach (plainOf Q) G) :
    SOpReach Q (sconf Q ⟨G, ∅⟩) := by
  induction hG with
  | refl =>
    change SOpReach Q (sconf Q ⟨Graph.init Q.mem, ∅⟩)
    rw [sconf_init]
    exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    obtain ⟨t, hs⟩ := hs
    exact ih.tail ⟨t, sOpStep_of_mstep (Finset.notMem_empty t) hs⟩

/-- The configuration of an execution is reachable: the error events are
added one thread at a time. -/
theorem sOpReach_of_execESC {E : EGraph} (hE : Q.ExecESC E) : SOpReach Q (sconf Q E) := by
  have hP := execESC_iff_plain.mp hE
  have key : ∀ S : Finset Tid, S ⊆ E.errs → SOpReach Q (sconf Q ⟨E.G, S⟩) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => sOpReach_of_mreach (mreach_iff.mpr (greach_iff.mpr hP.1))
    | insert t S ht ih =>
      intro hsub
      have hS : Q.ExecESC ⟨E.G, S⟩ := execESC_iff_plain.mpr
        ⟨hP.1, fun t' ht' => hP.2 t' (hsub (Finset.mem_insert_of_mem ht'))⟩
      have herr : Q.step t (EGraph.trace ⟨E.G, S⟩ t) = some .err := by
        rw [EGraph.trace_of_not_mem ht]
        exact hP.2 t (hsub (Finset.mem_insert_self t S))
      exact (ih ((Finset.subset_insert t S).trans hsub)).tail ⟨t, sOpStep_of_err hS ht herr⟩
  exact key E.errs subset_rfl

/-- cor:op (1), for simple programs: the configurations of the consistent
executions are the reachable configurations. -/
theorem sconf_reach (Q : SProgram) (c : SConf Q) :
    (∃ E, Q.ExecESC E ∧ sconf Q E = c) ↔ SOpReach Q c := by
  constructor
  · rintro ⟨E, hE, rfl⟩
    exact sOpReach_of_execESC hE
  · intro h
    induction h with
    | refl =>
      refine ⟨⟨Graph.init Q.mem, ∅⟩, execESC_iff_plain.mpr ⟨⟨Graph.init_wf _, exec_init _,
        SC.cons_init _⟩, by simp⟩, sconf_init Q⟩
    | tail _ hs ih =>
      obtain ⟨t, hs⟩ := hs
      obtain ⟨E, hE, rfl⟩ := ih
      exact exists_execESC_of_sOpStep hE hs

/-- cor:op (2), as printed: `Q` is safe for `Bad_err` under SC iff no reachable
configuration enables an error action. -/
theorem safeE_badErr_iff_sOpReach (Q : SProgram) :
    Q.SafeE BadErr ↔ ∀ c, SOpReach Q c → ∀ t, (c.1 t).act ≠ some .err := by
  constructor
  · intro h c hc t hact
    obtain ⟨⟨G, S⟩, hE, rfl⟩ := (sconf_reach Q c).mpr hc
    have hP := execESC_iff_plain.mp hE
    have ha : Q.step t (EGraph.trace ⟨G, S⟩ t) = some .err := hact
    have hte : t ∉ S := by
      intro hte
      have hs := Q.stop t _ (hP.2 t hte)
      rw [EGraph.trace_of_mem hte, hs] at ha
      cases ha
    rw [EGraph.trace_of_not_mem hte] at ha
    have hE' : Q.ExecESC ⟨G, insert t S⟩ := execESC_iff_plain.mpr ⟨hP.1, fun t' ht' => by
      rcases Finset.mem_insert.mp ht' with rfl | ht'
      · exact ha
      · exact hP.2 t' ht'⟩
    exact h _ hE' ⟨t, Finset.mem_insert_self t S⟩
  · rintro h ⟨G, S⟩ hE ⟨t, ht⟩
    have hP := execESC_iff_plain.mp hE
    have hE0 : Q.ExecESC ⟨G, ∅⟩ := execESC_iff_plain.mpr ⟨hP.1, by simp⟩
    refine h _ ((sconf_reach Q _).mp ⟨_, hE0, rfl⟩) t ?_
    change Q.step t (EGraph.trace ⟨G, ∅⟩ t) = some .err
    rw [EGraph.trace_of_not_mem (Finset.notMem_empty t)]
    exact hP.2 t ht

/-- cor:op (3), for simple programs: if the listed threads are finite-state,
there are finitely many reachable configurations. -/
theorem sOpReach_finite (Q : SProgram) (hfin : ∀ t ∈ Q.threads, Finite (SSt (Q.step t))) :
    {c | SOpReach Q c}.Finite := by
  classical
  -- the actions of the states of the listed threads
  let A : Set SAct := {a | ∃ t ∈ Q.threads, ∃ s : SSt (Q.step t), s.act = some a}
  have hA : A.Finite := by
    refine (Set.Finite.biUnion (List.finite_toSet Q.threads)
      (t := fun t => {a | ∃ s : SSt (Q.step t), s.act = some a}) (fun t ht => ?_)).subset ?_
    · have := hfin t ht
      exact ((Set.finite_range (fun s : SSt (Q.step t) => s.act)).preimage
        (Option.some_injective _).injOn).subset (fun a ⟨s, hs⟩ => ⟨s, hs⟩)
    · rintro a ⟨t, ht, s, hs⟩
      exact Set.mem_biUnion ht ⟨s, hs⟩
  let wl : SAct → Loc := fun a =>
    match a with
    | .write x _ => x
    | .read x => x
    | .err => 0
  let wv : SAct → Val := fun a =>
    match a with
    | .write _ v => v
    | .read _ => 0
    | .err => 0
  let L : Set Loc := wl '' A
  have hL : L.Finite := hA.image _
  let V : Set Val := wv '' A ∪ Q.mem '' L
  have hV : V.Finite := (hA.image _).union (hL.image _)
  let T : Set Tid := {t | t ∈ Q.threads}
  have iT : Finite ↥T := (List.finite_toSet Q.threads).to_subtype
  have iL : Finite ↥L := hL.to_subtype
  have iV : Finite ↥V := hV.to_subtype
  have iS : ∀ t : ↥T, Finite (SSt (Q.step t)) := fun t => hfin t t.2
  have i1 : Finite ((t : ↥T) → SSt (Q.step t)) := Pi.finite
  have i2 : Finite (↥L → ↥V) := Pi.finite
  have i3 : Finite (((t : ↥T) → SSt (Q.step t)) × (↥L → ↥V)) := inferInstance
  let F : ((t : ↥T) → SSt (Q.step t)) × (↥L → ↥V) → SConf Q := fun sm =>
    (fun t => if h : t ∈ Q.threads then sm.1 ⟨t, h⟩ else SSt.mk (Q.step t) [],
     fun x => if h : x ∈ L then (sm.2 ⟨x, h⟩ : Val) else Q.mem x)
  refine (Set.finite_range F).subset ?_
  intro c hc
  have inv : (∀ t, t ∉ Q.threads → c.1 t = SSt.mk (Q.step t) []) ∧
      (∀ x, c.2 x = Q.mem x ∨ SAct.write x (c.2 x) ∈ A) := by
    induction hc with
    | refl => exact ⟨fun _ _ => rfl, fun _ => Or.inl rfl⟩
    | @tail c c' _ hs ih =>
      obtain ⟨t, a, hact, hc'⟩ := hs
      obtain ⟨i1, i2⟩ := ih
      have ht : t ∈ Q.threads := by
        by_contra ht
        rw [i1 t ht, SSt.act_mk, Q.step_none t ht] at hact
        cases hact
      have hkeep : ∀ v, ∀ t', t' ∉ Q.threads →
          Function.update c.1 t ((c.1 t).app v) t' = SSt.mk (Q.step t') [] := by
        intro v t' ht'
        have hne : t' ≠ t := fun h => ht' (h ▸ ht)
        rw [Function.update_of_ne hne]
        exact i1 t' ht'
      cases a with
      | write x v =>
        have hc'' : c' = (Function.update c.1 t ((c.1 t).app none), Function.update c.2 x v) :=
          hc'
        subst hc''
        refine ⟨hkeep none, fun y => ?_⟩
        change Function.update c.2 x v y = Q.mem y ∨
          SAct.write y (Function.update c.2 x v y) ∈ A
        by_cases hy : y = x
        · subst hy
          rw [Function.update_self]
          exact Or.inr ⟨t, ht, c.1 t, hact⟩
        · rw [Function.update_of_ne hy]
          exact i2 y
      | read x =>
        have hc'' : c' = (Function.update c.1 t ((c.1 t).app (some (c.2 x))), c.2) := hc'
        subst hc''
        exact ⟨hkeep _, i2⟩
      | err =>
        have hc'' : c' = (Function.update c.1 t ((c.1 t).app none), c.2) := hc'
        subst hc''
        exact ⟨hkeep _, i2⟩
  obtain ⟨i1, i2⟩ := inv
  have hmemV : ∀ x : ↥L, c.2 x ∈ V := by
    intro x
    rcases i2 x with h | hv
    · rw [h]
      exact Or.inr ⟨x, x.2, rfl⟩
    · exact Or.inl ⟨_, hv, rfl⟩
  refine ⟨(fun t => c.1 t, fun x => ⟨c.2 x, hmemV x⟩), ?_⟩
  refine Prod.ext (funext fun t => ?_) (funext fun x => ?_)
  · by_cases h : t ∈ Q.threads
    · simp [F, h]
    · simp [F, h, i1 t h]
  · by_cases h : x ∈ L
    · simp [F, h]
    · have hx : c.2 x = Q.mem x :=
        (i2 x).resolve_right (fun hv => h ⟨_, hv, rfl⟩)
      simp [F, h, hx]

end Trust
