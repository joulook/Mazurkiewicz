import Mazurkiewicz.Induction.MP.ErrSend

/-!
# Message passing: errors as sends (lem:mp-errenc, terminal executions)

`induction-popl`, `mp.tex`, lem:mp-errenc (mp.tex:432-444), last clause, for the graphs and
programs of the Must port. The program `Q̂'` and `Ψ` are in `MP/ErrSend.lean`.

## Paper items covered

* "`Ψ` ... restricts to a bijection `Term(Q') → Term(Q̂')`" (mp.tex:442-443):
  `psiE_bijOn_term`, with the inverse `term_psiEInv`.
* The proof's step (mp.tex:454-457: "a send to `ν` matches no receive, ... terminal executions
  correspond"): `stuck_psiE_iff` (a thread is stuck in `G` iff in `Ψ(G)`) and `term_psiE_iff`.

## Differences from the paper

* `Term(Q')` is the port's `Term Model.asyn` (`MP/Steps.lean`): the reachable graphs without a
  step. The correspondence is proved through lem:terminal (`term_iff_stuck`: terminal iff every
  thread with a next label is stuck) instead of through lem:mp-step.
* Labels carry a communication tag. The encoded send `S_m(ν, v_e)` has a generic tag `m`, not
  constrained to be the tag of the program; the paper's instance is `m := .asyn` with
  `.asyn`-tagged programs (mp.tex:465).
* The port has no initial memory and no initialisation event, and stores ND outcomes separately
  (`Graph.nd`).
* Paper sequential programs have prefix-closed domains and stop after an error for every
  appended value; a Lean `Program` requires neither (only the trace extended by `none` must end
  the thread after an error). This suffices for executions but broadens the program type.
* Thread identifiers are `ℕ`; the side conditions are universal: `NoSendTo ν` over every
  identifier, trace, model and value, `OnlySends ν` over every trace of `ν`.
* "executions" in the lemma means the structural executions of prelim.tex:315
  (`psiE_bijOn_exec` in `MP/ErrSend.lean`); terminal executions are consistent, so here the
  consistent executions `ExecM Model.asyn` are used, which is an additional restriction, not a
  second reading.
* Only the model `asyn` is treated (rem:mp-scope), not `p2p`. The safety transfer for `Bad_err`
  is not stated here.

## Conventions

Namespace `Must.Ind`, as `MP/ErrSend.lean`.
-/

namespace Must

namespace Ind

open Graph

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {m : Comm} {ν : Tid} {ve : Val} {P : Program Q} {G H : Graph Q}

omit [DecidableEq Q] [Membership Val Q] in
theorem encLab_eq_of_ne_error {l : Lab Q} (h : l ≠ .error) : encLab m ν ve l = l := by
  cases l <;> simp_all [encLab]

omit [DecidableEq Q] in
/-- On an `EG` graph a send is unread by the receives of the graph iff it is the source of no
receive. -/
theorem forall_rf_ne_iff (hG : G.EG) (s : Ev Q) :
    (∀ r ∈ G.events, G.rf r ≠ some (.snd s)) ↔ ∀ r, G.rf r ≠ some (.snd s) :=
  ⟨fun h r hr => h r ((hG.rf_isSome r).mp (by simp [hr])).1 hr, fun h r _ => h r⟩

/-- A thread is stuck in `G` iff it is stuck in `Ψ(G)`. -/
theorem stuck_psiE_iff (hos : P.OnlySends ν) (hG : G.Wf) (t : Tid) :
    Stuck (P.errEnc m ν ve) (G.psiE m ν ve) t ↔ Stuck P G t := by
  have hEG := eg_of_wf hG
  have hEG' : (G.mapLabG (encLab m ν ve)).EG := psiE_eg hEG
  unfold Stuck
  rw [psiE_trace hEG, psiE_cnt hEG, errEnc_step, psiE_eq_mapLabG]
  constructor
  · rintro ⟨l, hl, hB, hU⟩
    obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
    have hne : l' ≠ .error := by
      rintro rfl
      simp [encLab, Lab.IsRecvB] at hB
    rw [encLab_eq_of_ne_error hne] at hB hU
    refine ⟨l', hl', hB, fun s hs hm => hU s ?_ hm⟩
    rw [Graph.mem_US] at hs ⊢
    exact ⟨mem_mapLabG_of_fix hs.1 (encLab_of_isSend hs.2.1), hs.2.1,
      (forall_rf_ne_iff hEG' s).mpr ((forall_rf_ne_iff hEG s).mp hs.2.2)⟩
  · rintro ⟨l, hl, hB, hU⟩
    have hne : l ≠ .error := by
      rintro rfl
      simp [Lab.IsRecvB] at hB
    refine ⟨l, by rw [hl]; simp [encLab_eq_of_ne_error hne], hB, fun s hs hm => ?_⟩
    rw [Graph.mem_US] at hs
    obtain ⟨a, ha, rfl⟩ := mem_mapLabG.mp hs.1
    by_cases hfix : encLab m ν ve a.lab = a.lab
    · rw [mapLab_eq_self hfix] at hs hm
      exact hU a ((Graph.mem_US _).mpr ⟨ha, hs.2.1,
        (forall_rf_ne_iff hEG a).mpr ((forall_rf_ne_iff hEG' a).mp hs.2.2)⟩) hm
    · have ha' : a.lab = .error := by
        by_contra h
        exact hfix (encLab_eq_of_ne_error h)
      obtain ⟨m', v, hd⟩ := hm.dst
      have hlab : (a.mapLab (encLab m ν ve)).lab = .send m ν ve := by
        change encLab m ν ve a.lab = _
        rw [ha']
        rfl
      rw [hlab] at hd
      injection hd with _ h2
      have h3 : t = ν := h2.symm
      rw [h3] at hl
      exact (hos _ l hl).not_isRecv hB.isRecv

/-- A consistent execution of `P` is terminal iff its image under `Ψ` is a terminal execution of
`Q̂'`. -/
theorem term_psiE_iff (hos : P.OnlySends ν) (hG : ExecM Model.asyn P G) :
    Term Model.asyn (P.errEnc m ν ve) (G.psiE m ν ve) ↔ Term Model.asyn P G := by
  have hw : G.Wf := (Model.asyn : Model Q).wf _ hG.2
  have hEG := eg_of_wf hw
  have hG' : ExecM Model.asyn (P.errEnc m ν ve) (G.psiE m ν ve) :=
    ⟨psiE_exec hEG hG.1, (psiE_cons_iff hEG).mpr hG.2⟩
  rw [term_iff_stuck hG', term_iff_stuck hG]
  refine forall_congr' (fun t => imp_congr_right (fun _ =>
    imp_congr ?_ (stuck_psiE_iff hos hw t)))
  rw [psiE_trace hEG, errEnc_step, Option.isSome_map]

/-- lem:mp-errenc, last clause: `Ψ` restricts to a bijection `Term(Q') → Term(Q̂')`. -/
theorem psiE_bijOn_term (hns : P.NoSendTo ν) (hos : P.OnlySends ν) :
    Set.BijOn (Graph.psiE m ν ve) {G | Term Model.asyn P G}
      {H | Term Model.asyn (P.errEnc m ν ve) H} := by
  have hb := psiE_bijOn_execM (m := m) (ve := ve) hns hos
  refine ⟨fun G hT => (term_psiE_iff hos (mreach_iff.mp hT.1)).mpr hT,
    hb.injOn.mono (fun G hT => mreach_iff.mp hT.1), fun H hT => ?_⟩
  obtain ⟨G, hG, rfl⟩ := hb.surjOn (mreach_iff.mp hT.1)
  exact ⟨G, (term_psiE_iff hos hG).mp hT, rfl⟩

/-- The inverse on terminal executions. -/
theorem term_psiEInv (hns : P.NoSendTo ν) (hos : P.OnlySends ν)
    (hH : Term Model.asyn (P.errEnc m ν ve) H) :
    Term Model.asyn P (H.psiEInv m ν ve) ∧ (H.psiEInv m ν ve).psiE m ν ve = H := by
  have hX : ExecM Model.asyn (P.errEnc m ν ve) H := mreach_iff.mp hH.1
  have hEG := eg_of_wf ((Model.asyn : Model Q).wf _ hX.2)
  obtain ⟨h1, h2⟩ := psiEInv_exec hns hos hEG hX.1
  have hinv := psiE_psiEInv hEG hX.1
  have hc : (Model.asyn : Model Q).cons (H.psiEInv m ν ve) := by
    refine (psiE_cons_iff (m := m) (ν := ν) (ve := ve) h1).mp ?_
    rw [hinv]
    exact hX.2
  refine ⟨(term_psiE_iff (m := m) (ve := ve) hos ⟨h2, hc⟩).mp ?_, hinv⟩
  rw [hinv]
  exact hH

end Ind

end Must
