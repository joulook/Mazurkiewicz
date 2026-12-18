import Mazurkiewicz.Jmt.Structure

/-!
# Validity does not depend on the synchronization order component

Two executions *agree up to the synchronization order* if they have the same
actions, reads-from map, written values, happens-before and synchronizes-with
relations. If every execution of a program `Ex` agrees up to the
synchronization order with an execution of a program `Ex'`, then validity
transfers from `Ex` to `Ex'` along this relation, provided (J3) is redundant
in both (`Jmt.SyncSet`).

This is used for thread start and join. There the synchronization order of
JLS §17.4.4 also orders the start and join actions and the first and last
action of a thread, but only its restriction to the volatile accesses enters
happens-before and synchronizes-with. Taking for `Ex'` the executions with
the synchronization order restricted to the volatile accesses, the statement
says that an execution is valid iff its restriction is.

The same statement is used for monitors. There `Ex'` are the executions whose
synchronization order is restricted to the volatile accesses and the
outermost lock events. A lock key does not determine whether its event is
outermost, so the two programs are not related by a set of keys; the
statement only needs `Jmt.SyncSet` for each of them, with the keys of all
synchronization actions (monitor events included) as the set. The order
facts on monitor events are in `Mazurkiewicz/Jmt/Monitor.lean`.

Main statements: `Jmt.Valid'.of_eqButSo`, `Jmt.valid_iff_of_eqButSo`.
-/

namespace Jmt

variable {Key Val : Type*}

/-- Two executions agree in every component except the synchronization
order. -/
structure KExec.EqButSo (E E' : KExec Key Val) : Prop where
  A : E.A = E'.A
  rf : E.rf = E'.rf
  val : E.val = E'.val
  hb : E.hb = E'.hb
  sw : E.sw = E'.sw
  ssw : E.ssw = E'.ssw

theorem KExec.EqButSo.symm {E E' : KExec Key Val} (h : E.EqButSo E') : E'.EqButSo E :=
  ⟨h.A.symm, h.rf.symm, h.val.symm, h.hb.symm, h.sw.symm, h.ssw.symm⟩

theorem KExec.EqButSo.frz {E E' : KExec Key Val} (h : E.EqButSo E') (C : Set Key) :
    E.frz C = E'.frz C := by
  ext p
  simp only [KExec.frz, Set.mem_ofPred_eq, h.ssw, h.hb]

/-- Validity without (J3) transfers along agreement up to the synchronization
order. -/
theorem Valid'.of_eqButSo {Ex Ex' : Set (KExec Key Val)} {init : Key} {T T' : KExec Key Val}
    (hsub : ∀ E ∈ Ex, ∃ E' ∈ Ex', E.EqButSo E') (hT : T.EqButSo T') (hT' : T' ∈ Ex')
    (h : Valid' Ex init T) : Valid' Ex' init T' := by
  obtain ⟨n, E, C, h⟩ := h
  have hn := h.pos
  -- the stage executions in `Ex'`; the last one is `T'`
  have hex : ∀ i, ∃ F : KExec Key Val,
      i < n → F ∈ Ex' ∧ (E (i + 1)).EqButSo F ∧ (i + 1 = n → F = T') := by
    intro i
    by_cases hi : i < n
    · by_cases hin : i + 1 = n
      · refine ⟨T', fun _ => ⟨hT', ?_, fun _ => rfl⟩⟩
        have h1 : E (i + 1) = T := by rw [hin]; exact h.en
        rw [h1]
        exact hT
      · obtain ⟨F, hF, hEF⟩ := hsub _ (h.ex i hi)
        exact ⟨F, fun _ => ⟨hF, hEF, fun h' => absurd h' hin⟩⟩
    · exact ⟨T', fun h' => absurd h' hi⟩
  choose F hF using hex
  have key : ∀ i < n, (E (i + 1)).EqButSo (F i) := fun i hi => (hF i hi).2.1
  refine ⟨n, fun k => F (k - 1), C, ?_⟩
  exact
    { pos := hn
      ex := fun i hi => by simpa using (hF i hi).1
      c0 := h.c0
      mono := h.mono
      cn := h.cn.trans hT.A
      en := by
        have h1 : n - 1 < n := by omega
        exact (hF (n - 1) h1).2.2 (by omega)
      j1 := fun i hi => by
        simp only [Nat.add_sub_cancel]
        rw [← (key i hi).A]
        exact h.j1 i hi
      j2 := fun i hi a ha b hb => by
        simp only [Nat.add_sub_cancel]
        rw [← (key i hi).hb, ← hT.hb]
        exact h.j2 i hi a ha b hb
      j4 := fun i hi a ha => by
        simp only [Nat.add_sub_cancel]
        rw [← (key i hi).val, ← hT.val]
        exact h.j4 i hi a ha
      j5 := fun i hi a ha => by
        simp only [Nat.add_sub_cancel]
        rw [← (key i hi).rf, ← hT.rf]
        exact h.j5 i hi a ha
      j6 := fun i hi r w hw hr => by
        simp only [Nat.add_sub_cancel] at hw ⊢
        rw [← (key i hi).rf] at hw
        rw [← (key i hi).hb]
        exact h.j6 i hi r w hw hr
      j7 := fun i hi r hr hr' w hw => by
        simp only [Nat.add_sub_cancel] at hw
        rw [← (key i hi).rf] at hw
        rw [← hT.rf]
        exact h.j7 i hi r hr hr' w hw
      j8 := fun i hi j hij hj p hp => by
        simp only [Nat.add_sub_cancel] at hp ⊢
        rw [← (key i hi).frz] at hp
        rw [← (key j hj).sw]
        exact h.j8 i hi j hij hj p hp }

/-- **Reduction.** Let every execution of `Ex` agree up to the
synchronization order with one of `Ex'` and conversely, and let (J3) be
redundant in both. Then executions that agree up to the synchronization order
are both valid or both invalid. -/
theorem valid_iff_of_eqButSo {Ex Ex' : Set (KExec Key Val)} {init : Key} {V V' : Set Key}
    (hreg : ∀ E ∈ Ex, E.Regular) (hreg' : ∀ E ∈ Ex', E.Regular)
    (hV : SyncSet Ex init V) (hV' : SyncSet Ex' init V')
    (hsub : ∀ E ∈ Ex, ∃ E' ∈ Ex', E.EqButSo E')
    (hsub' : ∀ E' ∈ Ex', ∃ E ∈ Ex, E'.EqButSo E)
    {T T' : KExec Key Val} (hT : T.EqButSo T') (hmem : T ∈ Ex) (hmem' : T' ∈ Ex') :
    Valid Ex init T ↔ Valid Ex' init T' := by
  constructor
  · intro h
    exact (valid'_iff_valid hreg' hV' T').1
      (Valid'.of_eqButSo hsub hT hmem' ((valid'_iff_valid hreg hV T).2 h))
  · intro h
    exact (valid'_iff_valid hreg hV T).1
      (Valid'.of_eqButSo hsub' hT.symm hmem ((valid'_iff_valid hreg' hV' T').2 h))

end Jmt
