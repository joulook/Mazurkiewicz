import Mazurkiewicz.Induction.ErrEnc
import Mazurkiewicz.Induction.Interleave

/-!
# Assertion safety by full executions and by configurations

`induction-popl`, `concepts.tex`, cor:full (second sentence) and cor:op (2),
for simple programs.

* cor:full, second sentence: `safeE_badErr_iff_full`. No markers are used.
  An error action becomes "no action" in a plain program (`plainOf`); the
  plain part of an execution with an error event is a reachable graph of that
  program, it extends to a full one (`exists_full_extension`), and the threads
  whose next action there is an error get their error event back.
* cor:op (2), for the encoding: `safeE_badErr_iff_opReach_enc`, with the
  helper `enc_step_eq_mark_iff`. It is stated on the configurations of `Q̂`,
  where the error step writes the marker. cor:op (2) as printed, on
  configurations with an error row, is `safeE_badErr_iff_sOpReach` in
  `ErrInterleave.lean`.
-/

namespace Trust

open Program

variable (m : Markers) {Q : SProgram}

/-! ### cor:full, second sentence -/

/-- The plain action of a simple action; an error is no action. -/
private def plainAct : SAct → Option Act
  | .read x => some (.read x)
  | .write x v => some (.write x v)
  | .err => none

/-- `Q` with its error actions removed. -/
def plainOf (Q : SProgram) : Program where
  threads := Q.threads
  threads_nodup := Q.threads_nodup
  step := fun t u => (Q.step t u).bind plainAct
  mem := Q.mem
  step_none := fun t ht => by simp [Q.step_none t ht]

theorem plainOf_step_eq_some {t : Tid} {u : List (Option Val)} {a : Act} :
    (plainOf Q).step t u = some a ↔ Q.step t u = some (SAct.ofAct a) := by
  change (Q.step t u).bind plainAct = _ ↔ _
  cases h : Q.step t u with
  | none => simp
  | some b => cases a <;> cases b <;> simp [plainAct, SAct.ofAct]

private theorem plainOf_step_eq_none {t : Tid} {u : List (Option Val)} :
    (plainOf Q).step t u = none ↔ Q.step t u = none ∨ Q.step t u = some .err := by
  change (Q.step t u).bind plainAct = none ↔ _
  cases h : Q.step t u with
  | none => simp
  | some b => cases b <;> simp [plainAct]

private theorem plainOf_bounded {n : ℕ} (hn : Q.Bounded n) : (plainOf Q).Bounded n :=
  fun t u hu => plainOf_step_eq_none.mpr (Or.inl (hn t u hu))

/-- The trace of a thread in a prefix is an initial segment of its trace. -/
private theorem trace_of_isPrefixOf' {G G' : Graph} (hG' : G'.Wf) (hp : G.IsPrefixOf G')
    (t : Tid) : ∃ l, G'.trace t = G.trace t ++ l := by
  have hG := hG'.of_isPrefixOf hp
  obtain ⟨s, hcl, rfl⟩ := hp
  have hi : (G'.restrict s).cnt t ≤ G'.cnt t :=
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)
  have hkeep : ∀ q ∈ G'.events, q.tid = t → q.idx < (G'.restrict s).cnt t →
      q ∈ G'.events ∩ s := by
    intro q hq ht hlt
    obtain ⟨q₀, hq₀, ht₀, hi₀⟩ := (hG.exists_idx_iff t q.idx).mpr hlt
    have hq₀' : q₀ ∈ G'.events ∩ s := hq₀
    have := hG'.idx_inj q₀ (Finset.mem_inter.mp hq₀').1 q hq (ht₀.trans ht.symm) hi₀
    exact this ▸ hq₀'
  have htr : (G'.restrict s).trace t = G'.traceBefore t ((G'.restrict s).cnt t) :=
    Graph.traceBefore_restrict_of_keep hG' hi
      (fun q hq ht hlt => (Finset.mem_inter.mp (hkeep q hq ht hlt)).2)
      (fun q hq ht hlt w hw => Graph.evSet_mono Finset.inter_subset_right
        (hcl (Or.inr ⟨q, rfl, hq, hw⟩) (hkeep q hq ht hlt)))
  rw [htr, Graph.traceBefore_eq_take G' t hi]
  exact ⟨(G'.trace t).drop ((G'.restrict s).cnt t), (List.take_append_drop _ _).symm⟩

/-- A thread with no next action in a prefix has the same trace in the
extension. -/
private theorem trace_eq_of_stuck {P : Program} {G G' : Graph} (hG' : G'.Wf) (hE : P.Exec G')
    (hp : G.IsPrefixOf G') {t : Tid} (hs : P.step t (G.trace t) = none) :
    G'.trace t = G.trace t := by
  obtain ⟨l, hl⟩ := trace_of_isPrefixOf' hG' hp t
  cases l with
  | nil => rw [hl, List.append_nil]
  | cons v l =>
    exfalso
    have hlen := congrArg List.length hl
    rw [Graph.trace_length, List.length_append, Graph.trace_length, List.length_cons] at hlen
    have hlt : G.cnt t < G'.cnt t := by omega
    obtain ⟨e, he, het, hei⟩ := (hG'.exists_idx_iff t (G.cnt t)).mpr hlt
    have h := hE.2 e he
    rw [het, hei, Graph.traceBefore_eq_take G' t hlt.le, hl,
      List.take_left' (Graph.trace_length G t), hs] at h
    cases h

/-- cor:full, second sentence: a bounded simple program is safe for `Bad_err`
under SC iff no full execution in `Exec_SC(Q)` contains an error event. -/
theorem safeE_badErr_iff_full {Q : SProgram} {n : ℕ} (hn : Q.Bounded n) :
    Q.SafeE BadErr ↔ ∀ E, Q.FullESC E → E.errs = ∅ := by
  classical
  constructor
  · intro h E hE
    by_contra hne
    exact h E hE.1 (Finset.nonempty_iff_ne_empty.mpr hne)
  · rintro h E ⟨hwf, ⟨hmem, hev, herr⟩, hc⟩ ⟨t₀, ht₀⟩
    have hG : GReach (plainOf Q) SC E.G :=
      greach_iff.mpr ⟨hwf, ⟨hmem, fun e he => plainOf_step_eq_some.mpr (hev e he)⟩,
        (EGraph.consE_iff E).mp hc⟩
    obtain ⟨Gf, hGf, hfull, hp⟩ := exists_full_extension (plainOf_bounded hn) hG
    have hGf' := greach_iff.mp hGf
    obtain ⟨errs', hmem'⟩ : ∃ s : Finset Tid, ∀ t, t ∈ s ↔
        (t ∈ Q.threads ∨ t ∈ E.errs) ∧ Q.step t (Gf.trace t) = some .err :=
      ⟨(Q.threads.toFinset ∪ E.errs).filter (fun t => Q.step t (Gf.trace t) = some .err),
        fun t => by simp [Finset.mem_filter]⟩
    have htr₀ : Gf.trace t₀ = E.G.trace t₀ :=
      trace_eq_of_stuck hGf'.1 hGf'.2.1 hp (plainOf_step_eq_none.mpr (Or.inr (herr t₀ ht₀)))
    have hfe : Q.FullESC ⟨Gf, errs'⟩ := by
      refine ⟨⟨hGf'.1, ⟨hGf'.2.1.1, fun e he => plainOf_step_eq_some.mp (hGf'.2.1.2 e he),
        fun t ht => ((hmem' t).mp ht).2⟩, (EGraph.consE_iff _).mpr hGf'.2.2⟩, fun t ht => ?_⟩
      have hf := (Program.full_iff.mp hfull) t ht
      change Q.step t (Gf.trace t ++ if t ∈ errs' then [none] else []) = none
      by_cases hte : t ∈ errs'
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hte)]
        exact Q.stop _ _ ((hmem' t).mp hte).2
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hte), List.append_nil]
        rcases plainOf_step_eq_none.mp hf with hn' | he'
        · exact hn'
        · exact absurd ((hmem' t).mpr ⟨Or.inl ht, he'⟩) hte
    have hne : errs' = ∅ := h _ hfe
    have hin : t₀ ∈ errs' := (hmem' t₀).mpr ⟨Or.inr ht₀, by rw [htr₀]; exact herr t₀ ht₀⟩
    rw [hne] at hin
    simp at hin

/-! ### cor:op (2), for the encoding -/

/-- The encoded action of `t` is the write of `v_e` to the marker of `t` iff
the action of `Q` is an error. -/
theorem enc_step_eq_mark_iff (hQ : Q.NoMark m) (t : Tid) (u : List (Option Val)) :
    (Q.enc m).step t u = some (.write (m.lam t) m.ve) ↔ Q.step t u = some .err := by
  change (Q.step t u).map (SAct.enc m t) = _ ↔ _
  cases h : Q.step t u with
  | none => simp
  | some a =>
    cases a with
    | read x => simp [SAct.enc]
    | write x v =>
      constructor
      · intro h'
        change some (Act.write x v) = some (Act.write (m.lam t) m.ve) at h'
        have hx : x = m.lam t := (Act.write.inj (Option.some.inj h')).1
        have := (hQ t u).2 x v h
        rw [hx, m.own_lam] at this
        cases this
      · intro h'
        cases h'
    | err => simp [SAct.enc]

/-- The encoded counterpart of cor:op (2): `Q` is safe for `Bad_err` iff no
reachable configuration enables an error. It is stated on the configurations
of the encoded program `Q̂`, where the error step of `t` is the write of `v_e`
to the marker `λ_t` (and so may change the memory at `λ_t`), whereas the
error step of the paper leaves the memory unchanged. Under `NoMark` the
local states of `Q̂_t` and `Q_t` coincide. cor:op (2) as printed, with an
error row that leaves the memory unchanged, is `safeE_badErr_iff_sOpReach`
in `ErrInterleave.lean`. -/
theorem safeE_badErr_iff_opReach_enc (hQ : Q.NoMark m) :
    Q.SafeE BadErr ↔
      ∀ c, OpReach (Q.enc m) c → ∀ t, (c.1 t).act ≠ some (Act.write (m.lam t) m.ve) := by
  constructor
  · intro h c hc t hact
    have hsafe := (safeE_badErr_iff m hQ).mp h
    obtain ⟨G, hG, rfl⟩ := (conf_reach _ c).mpr hc
    have hG' : ExecSC (Q.enc m) G := greach_iff.mp hG
    have ha : (Q.enc m).step t (G.trace t) = some (.write (m.lam t) m.ve) := hact
    have ht : t ∈ (Q.enc m).threads := by
      by_contra ht
      rw [hG'.trace_of_not_mem ht, (Q.enc m).step_none t ht] at ha
      cases ha
    obtain ⟨G', hstep, hev⟩ := exists_mstep hG' ht ha
    refine hsafe G' (hG.tail hstep.gstep) ⟨⟨t, G.cnt t, .write (m.lam t) m.ve⟩, ?_, ?_⟩
    · rw [hev]
      exact Finset.mem_insert_self _ _
    · exact (EGraph.mk G ∅).isMark_mark m t
  · rintro h E hE ⟨t, ht⟩
    have hD0 : DTail m ⟨E.G, ∅⟩ := (hE.2.1.dTail m hQ hE.1 : DTail m E)
    have hE0 : Q.ExecESC ⟨E.G, ∅⟩ :=
      ⟨hE.1, ⟨hE.2.1.1, hE.2.1.2.1, fun t ht => by simp at ht⟩,
        (EGraph.consE_iff _).mpr ((EGraph.consE_iff E).mp hE.2.2)⟩
    have hX := (execESC_iff m hQ hD0).mp hE0
    rw [EGraph.psi_empty] at hX
    have hc := (conf_reach (Q.enc m) _).mp ⟨E.G, greach_iff.mpr hX, rfl⟩
    exact h _ hc t ((enc_step_eq_mark_iff m hQ t _).mpr (hE.2.1.2.2 t ht))

end Trust
