import Mazurkiewicz.Mixed.Proof.ExclComplete
import Mazurkiewicz.Mixed.Proof.Finite

/-!
# Mixed with exclusive accesses: the collision

A reached configuration that is not full and has no step has as next event the write of a
prospective pair, and that write has no place (`collision_of_blockedE`, `Condpor.Rmw.collision_of_blocked`).
`ReachE.exists_stepE` gives a non-revisit step from a reached configuration that is not full,
when the write of a prospective pair has a place; the write clauses give the place when the
read of the pair reads the `co`-last write. For `scX`, `scX_place` gives the place unless the
write of a completed pair at the same location occupies the slot after the shared source
(`collision_of_blocked_scX`).

The same holds for every scheduler with the mate rule: `MatePlacedN`, `matePlaced_of_addLikeN`,
`ReachN.exists_stepN`, `reaches_full_of_placedN`, `reaches_fullN`, `blocked_of_fruitlessN`,
`collision_of_blockedN`; the statements for `nextE` are their instances.
-/

namespace Mixed.Pf

open Relation

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-- Placing a write directly after the `co`-last write of its location is adding it `co`-last. -/
theorem Graph.Wf.addAt_maxWrite {G : Graph Q} (hG : G.Wf) {e : Ev Q} {x : Loc}
    (hx : e.IsWriteOf x) : G.addAt e (G.maxWrite x) = G.add e none none none := by
  unfold Graph.addAt Graph.add
  congr 1
  funext y
  by_cases hy : e.IsWriteOf y
  · rw [if_pos hy, if_pos hy]
    obtain rfl := hx.loc_eq hy
    unfold Graph.maxWrite
    rcases h : (G.co x).getLast? with _ | p
    · rw [_root_.List.getLast?_eq_none_iff.mp h]
      rfl
    · obtain ⟨l, hl⟩ := _root_.List.getLast?_eq_some_iff.mp h
      have hnd := hG.co_nodup x
      rw [hl] at hnd ⊢
      have h := _root_.List.insertAfter_getLast hnd (by simp) e
      rw [_root_.List.getLast_append_singleton] at h
      simp only [Graph.placeAfter]
      rw [h]
  · rw [if_neg hy, if_neg hy]

theorem Graph.validPos_maxWrite (G : Graph Q) (x : Loc) : ValidPos G x (G.maxWrite x) := by
  unfold Graph.maxWrite
  rcases h : (G.co x).getLast? with _ | p
  · exact trivial
  · exact _root_.List.mem_of_getLast? h

variable {M : ModelX Q} {P : XProg Q} {tie : Tie Q}

/-- The read of a completed pair reads the location of its write. -/
theorem XProg.RMW.readOf {G : Graph Q} (hE : P.Exec G) {r w : Ev Q} {x : Loc}
    (h : P.RMW G r w) (hx : w.IsWriteOf x) : r.IsReadOf x := by
  obtain ⟨hr, hw, ht, hi, -, -, -, hXw⟩ := h
  obtain ⟨v, hv⟩ := hx
  have hlw := hE w hw
  rw [hv] at hlw
  obtain ⟨u₀, a, hu, -, hs0⟩ :=
    P.ex_write w.tid (G.traceBefore P.init w.tid w.idx) x v hXw hlw
  have htr : G.traceBefore P.init w.tid w.idx =
      G.traceBefore P.init w.tid r.idx ++ [G.retAt P.init w.tid r.idx] := by
    unfold Graph.traceBefore
    rw [hi, List.range_succ, List.map_append, List.map_singleton]
  rw [htr] at hu
  obtain ⟨h1, -⟩ := List.append_inj' hu rfl
  have hlr := hE r hr
  rw [← ht, h1, hs0] at hlr
  exact (Option.some.inj hlr).symm

/-- The write of a prospective pair has a place whenever its read does not read the `co`-last
write of its location (the premise of `ReachE.exists_stepE`). -/
def MatePlaced (M : ModelX Q) (P : XProg Q) (G : Graph Q) : Prop :=
  ∀ r e x s, M.nextE P G = some e → P.Mate G r e → e.IsWriteOf x → G.mrf r = some s →
    s ≠ G.maxWrite x → ∃ wp, ValidPos G x wp ∧ M.cons (G.addAt e wp)

/-- `MatePlaced` for the scheduler `next`. -/
def MatePlacedN (M : ModelX Q) (P : XProg Q) (next : Graph Q → Option (Ev Q)) (G : Graph Q) :
    Prop :=
  ∀ r e x s, next G = some e → P.Mate G r e → e.IsWriteOf x → G.mrf r = some s →
    s ≠ G.maxWrite x → ∃ wp, ValidPos G x wp ∧ M.cons (G.addAt e wp)

theorem matePlaced_iff {G : Graph Q} : MatePlaced M P G ↔ MatePlacedN M P (M.nextE P) G :=
  Iff.rfl

/-- A configuration reached by `StepE` is reached by the search for `nextE`. -/
theorem ReachE.reachN {c : Config Q} (h : ReachE M tie P c) : ReachN M tie (M.nextE P) c := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact .tail ih (stepE_iff_stepN.mp hs)

theorem reflTransGen_stepE_of_stepN {c c' : Config Q}
    (h : ReflTransGen (StepN M tie (M.nextE P)) c c') : ReflTransGen (StepE M tie P) c c' := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (stepE_iff_stepN.mpr hs)

/-- After an addition whose event, if a read, reads the `co`-last write, the only possible
prospective pair has that read, which reads the `co`-last write.
For every scheduler with the mate rule. -/
theorem matePlaced_of_addLikeN {next : Graph Q → Option (Ev Q)} (hσ : SchedE M P next)
    {c c' : Config Q} {e : Ev Q} (hc' : ReachN M tie next c')
    (hc : c.InvE M P.toProgram) (hA : Config.AddLike c c' e)
    (hrd : ∀ x, e.IsReadOf x → c'.G.mrf e = some
    (c'.G.maxWrite x)) : MatePlacedN M P next c'.G := by
  intro r w x s _ hm hx hs hne
  exfalso
  have hi' := (hc'.invE_pairOrd_pendOrd hσ).1
  have hlast : c'.order.getLast? = some e := by rw [hA.order]; simp
  rcases ((hc'.pairOrd_pendOrd hσ).2 r w hm).2 with hl | ⟨w₀, hl, hmw, -⟩
  · have hre : e = r := Option.some.inj (hlast.symm.trans hl)
    subst hre
    exact hne (Option.some.inj (hs.symm.trans (hrd x (hm.readOf hi'.exec hx))))
  · have hw₀ : e = w₀ := Option.some.inj (hlast.symm.trans hl)
    subst hw₀
    have hre : r ≠ e := by
      rintro rfl
      obtain ⟨_, y, _, hpy⟩ := hi'.wf.mrf_mem _ _ hmw
      exact hm.2.1.not_isWrite (Ev.IsWriteOf.isWrite hpy)
    rw [(hA.src r hre).2.1] at hmw
    exact hA.nmem (hc.wf.mrf_mem _ _ hmw).1

/-- After an addition whose event, if a read, reads the `co`-last write, the only possible
prospective pair has that read, which reads the `co`-last write. -/
theorem matePlaced_of_addLike {c c' : Config Q} {e : Ev Q} (hc' : ReachE M tie P c')
    (hc : c.InvE M P.toProgram) (hA : Config.AddLike c c' e)
    (hrd : ∀ x, e.IsReadOf x → c'.G.mrf e = some (c'.G.maxWrite x)) : MatePlaced M P c'.G :=
  matePlaced_of_addLikeN (schedE_nextE M P) hc'.reachN hc hA hrd

/-- **A non-revisit step exists** (`Condpor.Reach.exists_stepX`): from a reached configuration that
is not full, if the write of a prospective pair whose read does not read the `co`-last write has
a place. The step adds one event; a read reads the `co`-last write; so the successor satisfies the
premise again.
For every scheduler with the mate rule. -/
theorem ReachN.exists_stepN {next : Graph Q → Option (Ev Q)} (hσ : SchedE M P next)
    (hM : ExtensibleE P M) {c : Config Q} (hc : ReachN M tie next c)
    (hnf : ¬ M.FullM P.toProgram c.G) (H : MatePlacedN M P next c.G) :
    ∃ c', StepN M tie next c c' ∧ c'.G.events.card = c.G.events.card + 1 ∧
      MatePlacedN M P next c'.G := by
  have hi := (hc.invE_pairOrd_pendOrd hσ).1
  have hG := hi.cons
  have hw := hi.wf
  have hE := hi.exec
  obtain ⟨e, hn⟩ : ∃ e, next c.G = some e := by
    cases h : next c.G with
    | none => exact absurd ((hσ.none_iff _).mp h) hnf
    | some e => exact ⟨e, rfl⟩
  obtain ⟨hne, hidx⟩ := hσ.schedSel.nextEv_of_next hn
  obtain ⟨-, -, -, hU⟩ := ModelX.mem_availM_iff'.mp (hσ.avail _ _ hn)
  have pack : ∀ c', StepN M tie next c c' → Config.AddLike c c' e →
      (∀ x, e.IsReadOf x → c'.G.mrf e = some (c'.G.maxWrite x)) →
      ∃ c', StepN M tie next c c' ∧ c'.G.events.card = c.G.events.card + 1 ∧
        MatePlacedN M P next c'.G := fun c' hs hA hrd =>
    ⟨c', hs, by rw [hA.events, Finset.card_insert_of_notMem hA.nmem],
      matePlaced_of_addLikeN hσ (hc.tail hs) hi hA hrd⟩
  have hadd : ∀ src msrc out, Config.AddLike c (c.add e src msrc out) e := fun src msrc out =>
    Config.addLike_addN hσ.schedSel hi hn src msrc out
  have hwrite : ∀ x, e.IsWriteOf x → M.cons (c.G.add e none none none) →
      ∃ c', StepN M tie next c c' ∧ c'.G.events.card = c.G.events.card + 1 ∧
        MatePlacedN M P next c'.G := fun x hx hcons =>
    pack _ (.nrW hn hx (c.G.validPos_maxWrite x) (by rw [hw.addAt_maxWrite hx]; exact hcons))
      (Config.addLike_addAtN hσ.schedSel hi hn _) fun _ h => absurd hx.isWrite h.not_isWrite
  rcases e.cases_kind with hR | hS | hN | hL | hRd | hW
  · have hnr : ∀ x, ¬ e.IsReadOf x := fun x h => h.isRead.not_isRecv hR
    rcases hR.recvB_or_recvNB with hB | hNB
    · rcases hU with hU | ⟨s, hs, hcs⟩
      · exact absurd hB hU
      · exact pack _ (.nr ⟨hn, Or.inr (Or.inl ⟨hR, rfl, rfl, Or.inr ⟨s, hs, rfl⟩, hcs⟩)⟩)
          (hadd _ _ _) fun x h => absurd h (hnr x)
    · exact pack _ (.nr ⟨hn, Or.inr (Or.inl ⟨hR, rfl, rfl, Or.inl rfl, M.ext_bot _ e hG hidx hNB⟩)⟩)
        (hadd _ _ _) fun x h => absurd h (hnr x)
  · exact pack _ (.nr ⟨hn, Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hS, rfl, rfl, rfl, M.ext_send _ e hG hidx hS⟩)))⟩) (hadd _ _ _)
      fun _ h => (h.isRead.not_isSend hS).elim
  · obtain ⟨v, hv⟩ := Must.minVal_isSome (ndSet_nonempty hne hN)
    exact pack _ (.nr (src := none) (msrc := none) (out := some v)
      ⟨hn, Or.inl ⟨v, hN, Must.minVal_mem hv, rfl, rfl, rfl⟩⟩) (hadd _ _ _)
      fun _ h => (h.isRead.not_isND hN).elim
  · exact pack _ (.nr (src := none) (msrc := none) (out := none)
      ⟨hn, Or.inr (Or.inr (Or.inr (Or.inr ⟨hL, rfl, rfl, rfl⟩)))⟩) (hadd _ _ _)
      fun _ h => (h.isRead.not_isLoc hL).elim
  · obtain ⟨x, hx⟩ := hRd.exists_loc
    have hmw : some (c.G.maxWrite x) = some .init ∨
        ∃ w ∈ c.G.co x, some (c.G.maxWrite x) = some (.w w) := by
      unfold Graph.maxWrite
      rcases h : (c.G.co x).getLast? with _ | p
      · exact Or.inl rfl
      · exact Or.inr ⟨p, _root_.List.mem_of_getLast? h, rfl⟩
    refine pack _ (.nr ⟨hn, Or.inr (Or.inr (Or.inl
      ⟨x, hx, rfl, rfl, hmw, M.ext_read _ e x hG hidx hx⟩))⟩) (hadd _ _ _) fun y hy => ?_
    have hyx := hx.loc_eq hy
    subst hyx
    change Function.update c.G.mrf e (some (c.G.maxWrite x)) e =
      some ((c.G.add e none (some (c.G.maxWrite x)) none).maxWrite x)
    rw [Function.update_self]
    unfold Graph.maxWrite
    rw [Graph.add_co, if_neg (fun h => hx.not_isWrite h.isWrite)]
  · obtain ⟨x, hx⟩ := hW.exists_loc
    by_cases hf : P.ex e.tid (c.G.trace P.init e.tid) = true
    · obtain ⟨q, hq⟩ := XProg.exists_mate hw hE hne hW hf
      obtain ⟨s, hs⟩ : ∃ s, c.G.mrf q = some s :=
        Option.isSome_iff_exists.mp ((hw.mrf_isSome q).mpr ⟨hq.1, hq.2.1⟩)
      by_cases hsm : s = c.G.maxWrite x
      · exact hwrite x hx (hM.ext_wex _ q e x hw hE hG hq hx (hsm ▸ hs))
      · obtain ⟨wp, hv, hcons⟩ := H q e x s hn hq hx hs hsm
        exact pack _ (.nrW hn hx hv hcons) (Config.addLike_addAtN hσ.schedSel hi hn _)
          fun _ h => absurd hx.isWrite h.not_isWrite
    · exact hwrite x hx (hM.ext_write _ e x hw hE hG hne hx (by simpa using hf))

/-- **A non-revisit step exists** (`Condpor.Reach.exists_stepX`): from a reached configuration that
is not full, if the write of a prospective pair whose read does not read the `co`-last write has
a place. The step adds one event; a read reads the `co`-last write; so the successor satisfies the
premise again. -/
theorem ReachE.exists_stepE (hM : ExtensibleE P M) {c : Config Q} (hc : ReachE M tie P c)
    (hnf : ¬ M.FullM P.toProgram c.G) (H : MatePlaced M P c.G) :
    ∃ c', StepE M tie P c c' ∧ c'.G.events.card = c.G.events.card + 1 ∧
      MatePlaced M P c'.G := by
  obtain ⟨c', hs, h1, h2⟩ := hc.reachN.exists_stepN (schedE_nextE M P) hM hnf H
  exact ⟨c', stepE_iff_stepN.mpr hs, h1, h2⟩

/-- **The non-revisit continuation**: from a reached configuration satisfying `MatePlacedN`, the
non-revisit steps of `ReachN.exists_stepN` reach a full configuration; each adds one event.
For every scheduler with the mate rule. -/
theorem reaches_full_of_placedN {next : Graph Q → Option (Ev Q)} (hσ : SchedE M P next) {n : ℕ}
    (hb : P.Bounded n) (hM : ExtensibleE P M) :
    ∀ (k : ℕ) (c : Config Q), P.threads.length * n - c.G.events.card = k → ReachN M tie next c →
      MatePlacedN M P next c.G →
      ∃ c', ReflTransGen (StepN M tie next) c c' ∧ M.FullM P.toProgram c'.G := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro c hk hc hpl
  by_cases hf : M.FullM P.toProgram c.G
  · exact ⟨c, .refl, hf⟩
  obtain ⟨c₁, hs, hcard, hpl₁⟩ := hc.exists_stepN hσ hM hf hpl
  have hc₁ : ReachN M tie next c₁ := hc.tail hs
  have hi₁ := (hc₁.invE_pairOrd_pendOrd hσ).1
  have hle := card_le_of_bounded hi₁.wf hi₁.exec hb
  obtain ⟨c', h', hf'⟩ := ih _ (by omega) c₁ rfl hc₁ hpl₁
  exact ⟨c', ReflTransGen.head hs h', hf'⟩

/-- **The non-revisit continuation**: from a reached configuration satisfying `MatePlaced`, the
non-revisit steps of `ReachE.exists_stepE` reach a full configuration; each adds one event. -/
theorem reaches_full_of_placed {n : ℕ} (hb : P.Bounded n) (hM : ExtensibleE P M) :
    ∀ (k : ℕ) (c : Config Q), P.threads.length * n - c.G.events.card = k → ReachE M tie P c →
      MatePlaced M P c.G →
      ∃ c', ReflTransGen (StepE M tie P) c c' ∧ M.FullM P.toProgram c'.G := by
  intro k c hk hc hpl
  obtain ⟨c', h, hf⟩ := reaches_full_of_placedN (schedE_nextE M P) hb hM k c hk hc.reachN hpl
  exact ⟨c', reflTransGen_stepE_of_stepN h, hf⟩

/-- **The exit** (`Condpor.Rmw.reaches_full`): a reached configuration of a bounded program that is
full or has a step reaches a full one. If the premise of `ReachN.exists_stepN` holds, the
non-revisit continuation reaches a full configuration. Otherwise the next event is the write `e`
of a prospective pair without a place, so the supplied step is a revisit by `e`; after it the
only prospective pair has the revisited read, which reads `e`, and no completed pair reads `e`,
so `ExclExtensibleE` places its write, and the premise holds again.
For every scheduler with the mate rule. -/
theorem reaches_fullN {next : Graph Q → Option (Ev Q)} (hσ : SchedE M P next) {n : ℕ}
    (hb : P.Bounded n) (hM : ExtensibleE P M) (hX : ExclExtensibleE P M)
    {c : Config Q} (hc : ReachN M tie next c)
    (h : M.FullM P.toProgram c.G ∨ ∃ c₁, StepN M tie next c c₁) :
    ∃ c', ReflTransGen (StepN M tie next) c c' ∧ M.FullM P.toProgram c'.G := by
  by_cases hf : M.FullM P.toProgram c.G
  · exact ⟨c, .refl, hf⟩
  by_cases hpl : MatePlacedN M P next c.G
  · exact reaches_full_of_placedN hσ hb hM _ c rfl hc hpl
  obtain ⟨c₁, hs⟩ := h.resolve_left hf
  unfold MatePlacedN at hpl
  push Not at hpl
  obtain ⟨r, e, x, s, hn, hm, hx, hrs, -, hno⟩ := hpl
  have hc₁ : ReachN M tie next c₁ := hc.tail hs
  suffices hpl₁ : MatePlacedN M P next c₁.G by
    obtain ⟨c', h', hf'⟩ := reaches_full_of_placedN hσ hb hM _ c₁ rfl hc₁ hpl₁
    exact ⟨c', ReflTransGen.head hs h', hf'⟩
  have hi := (hc.invE_pairOrd_pendOrd hσ).1
  cases hs with
  | @nr e' src msrc out hnr =>
    exfalso
    have he : e' = e := Option.some.inj (hnr.1.symm.trans hn)
    subst he
    rcases hnr.2 with ⟨v, hN, -⟩ | ⟨hR, -⟩ | ⟨y, hy, -⟩ | ⟨hS, -⟩ | ⟨hL, -⟩
    · exact hx.isWrite.not_isND hN
    · exact hx.isWrite.not_isRecv hR
    · exact hy.isRead.not_isWrite hx.isWrite
    · exact hx.isWrite.not_isSend hS
    · exact hx.isWrite.not_isLoc hL
  | @nrW e' x' wp hn' hx' hv hcons =>
    exfalso
    have he : e' = e := Option.some.inj (hn'.symm.trans hn)
    subst he
    have hxx : x' = x := hx'.loc_eq hx
    subst hxx
    exact hno wp hv hcons
  | @revS e' r' hn' hS' _ _ =>
    exfalso
    have he : e' = e := Option.some.inj (hn'.symm.trans hn)
    subst he
    exact hx.isWrite.not_isSend hS'
  | @revW e' r' x' wp hn' hx' hg _ _ =>
    have he : e' = e := Option.some.inj (hn'.symm.trans hn)
    subst he
    intro q w y s' _ hm₁ hy hs₁ _
    obtain ⟨hnv, -⟩ := hσ.schedSel.nextEv_of_next hn
    have hHi : (c.add e' none none none).Inv Model.wfM P.toProgram :=
      Config.invS_iff.mp (guard_invS hi hnv (Or.inr hx.isWrite)).1
    obtain ⟨heH, hread, -⟩ := Config.add_facts hi hnv
    have hR := Config.revShapeW hHi hg hx' heH wp
    have hi₁ := (hc₁.invE_pairOrd_pendOrd hσ).1
    have hpp := hc.pairOrd_pendOrd hσ
    have hqr : q = r' := revisit_mate_eqN hσ hi hpp.1 hpp.2 hn hnv hg hR hi₁.wf hm₁
    subst hqr
    have hsq : s' = .w e' := by
      rcases hR.rd with ⟨-, hrf⟩ | ⟨-, hmrf⟩
      · exact absurd (hi₁.wf.rf_some hrf).2 hm₁.2.1.not_isRecv
      · exact Option.some.inj (hs₁.symm.trans hmrf)
    subst hsq
    refine hX _ q w y (.w e') hi₁.wf hi₁.exec hi₁.cons hm₁ hy hs₁ ?_
    rintro ⟨r'', w'', hrw, hr''⟩
    by_cases hq : r'' = q
    · subst hq
      have h1 := hi₁.wf.idx_lt_cnt hrw.2.1
      have ht : w.tid = r''.tid := nextEv_tid hm₁.2.2.2.2.1
      have h2 : w.idx = _ := P.idx_of_nextEv hm₁.2.2.2.2.1
      rw [hrw.2.2.1] at h1
      rw [ht] at h2
      have h3 := hrw.2.2.2.1
      have h4 := hm₁.2.2.2.2.2.1
      omega
    · exact (hread r'').2 ((hR.src r'' hrw.1 hq).2.symm.trans hr'')

/-- **The exit** (`Condpor.Rmw.reaches_full`): a reached configuration of a bounded program that is
full or has a step reaches a full one. If the premise of `ReachE.exists_stepE` holds, the
non-revisit continuation reaches a full configuration. Otherwise the next event is the write `e`
of a prospective pair without a place, so the supplied step is a revisit by `e`; after it the
only prospective pair has the revisited read, which reads `e`, and no completed pair reads `e`,
so `ExclExtensibleE` places its write, and the premise holds again. -/
theorem reaches_fullE {n : ℕ} (hb : P.Bounded n) (hM : ExtensibleE P M) (hX : ExclExtensibleE P M)
    {c : Config Q} (hc : ReachE M tie P c)
    (h : M.FullM P.toProgram c.G ∨ ∃ c₁, StepE M tie P c c₁) :
    ∃ c', ReflTransGen (StepE M tie P) c c' ∧ M.FullM P.toProgram c'.G := by
  have h' : M.FullM P.toProgram c.G ∨ ∃ c₁, StepN M tie (M.nextE P) c c₁ :=
    h.imp id fun ⟨c₁, hs⟩ => ⟨c₁, stepE_iff_stepN.mp hs⟩
  obtain ⟨c', h₁, hf⟩ := reaches_fullN (schedE_nextE M P) hb hM hX hc.reachN h'
  exact ⟨c', reflTransGen_stepE_of_stepN h₁, hf⟩

/-- A fruitless reached configuration is blocked (`Condpor.Rmw.blocked_of_fruitless`).
For every scheduler with the mate rule. -/
theorem blocked_of_fruitlessN {next : Graph Q → Option (Ev Q)} (hσ : SchedE M P next) {n : ℕ}
    (hb : P.Bounded n) (hM : ExtensibleE P M)
    (hX : ExclExtensibleE P M) {c : Config Q} (hc : ReachN M tie next c)
    (hfr : ¬ ∃ c', ReflTransGen (StepN M tie next) c c' ∧ M.FullM P.toProgram c'.G) :
    ¬ ∃ c₁, StepN M tie next c c₁ :=
  fun h => hfr (reaches_fullN hσ hb hM hX hc (Or.inr h))

/-- A fruitless reached configuration is blocked (`Condpor.Rmw.blocked_of_fruitless`). -/
theorem blocked_of_fruitlessE {n : ℕ} (hb : P.Bounded n) (hM : ExtensibleE P M)
    (hX : ExclExtensibleE P M) {c : Config Q} (hc : ReachE M tie P c)
    (hfr : ¬ ∃ c', ReflTransGen (StepE M tie P) c c' ∧ M.FullM P.toProgram c'.G) :
    ¬ ∃ c₁, StepE M tie P c c₁ :=
  fun h => hfr (reaches_fullE hb hM hX hc (Or.inr h))

/-- **Termination** of the exclusive search: the converse of `StepE` is well-founded on the
reachable configurations of a bounded program (from `stepN_wf`; no uniqueness is used). -/
theorem stepE_wf (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n) :
    WellFounded (fun b a : {c : Config Q // ReachE M tie P c} => StepE M tie P a.1 b.1) := by
  have hR : ∀ c, ReachE M tie P c → ReachN M tie (M.nextE P) c := fun c h => by
    induction h with
    | refl => exact .refl
    | tail _ hs ih => exact .tail ih (stepE_iff_stepN.mp hs)
  exact Subrelation.wf (fun h => stepE_iff_stepN.mp h)
    (InvImage.wf (fun a : {c : Config Q // ReachE M tie P c} =>
      (⟨a.1, hR a.1 a.2⟩ : {c : Config Q // ReachN M tie (M.nextE P) c}))
      (stepN_wf schedSel_nextE hT hb))

/-- **The collision** (`Condpor.Rmw.collision_of_blocked`): a reached configuration that is not
full and has no step has as next event the write of a prospective pair whose read has the source
of the read of a completed pair.
For every scheduler with the mate rule. -/
theorem collision_of_blockedN {next : Graph Q → Option (Ev Q)} (hσ : SchedE M P next)
    (hM : ExtensibleE P M) (hX : ExclExtensibleE P M) {c : Config Q}
    (hc : ReachN M tie next c) (hnf : ¬ M.FullM P.toProgram c.G)
    (hbl : ¬ ∃ c₁, StepN M tie next c c₁) :
    ∃ r e r' w' s, next c.G = some e ∧ P.Mate c.G r e ∧ c.G.mrf r = some s ∧
      P.RMW c.G r' w' ∧ c.G.mrf r' = some s := by
  by_contra hne
  have hi := (hc.invE_pairOrd_pendOrd hσ).1
  obtain ⟨c₁, hs₁, -⟩ := hc.exists_stepN hσ hM hnf fun r e x s hn hm hx hs _ =>
    hX c.G r e x s hi.wf hi.exec hi.cons hm hx hs fun ⟨r', w', h1, h2⟩ =>
      hne ⟨r, e, r', w', s, hn, hm, hs, h1, h2⟩
  exact hbl ⟨c₁, hs₁⟩

/-- **The collision** (`Condpor.Rmw.collision_of_blocked`): a reached configuration that is not
full and has no step has as next event the write of a prospective pair whose read has the source
of the read of a completed pair. -/
theorem collision_of_blockedE (hM : ExtensibleE P M) (hX : ExclExtensibleE P M) {c : Config Q}
    (hc : ReachE M tie P c) (hnf : ¬ M.FullM P.toProgram c.G)
    (hbl : ¬ ∃ c₁, StepE M tie P c c₁) :
    ∃ r e r' w' s, M.nextE P c.G = some e ∧ P.Mate c.G r e ∧ c.G.mrf r = some s ∧
      P.RMW c.G r' w' ∧ c.G.mrf r' = some s :=
  collision_of_blockedN (schedE_nextE M P) hM hX hc.reachN hnf
    fun ⟨c₁, hs⟩ => hbl ⟨c₁, stepE_iff_stepN.mpr hs⟩

/-- **The collision for `scX`, on one location.** Beyond `collision_of_blockedE`: the read of the
prospective pair, its write, the read and the write of the completed pair all access one location
`x`, and the completed pair's write is the immediate coherence successor of the shared source, so
the slot the prospective write needs is taken. (`collision_of_blockedE` alone allows the shared
source `init` to be read at two different locations.) Executable runs of `faa ‖ faa ‖ faa` exhibit
such configurations (an observation, not a theorem): two exclusive reads read the same source after
one of the two pairs has completed, and the remaining write then has no atomic place; the explorer
counts them as dead ends, not as results. -/
theorem collision_of_blocked_scX {c : Config Q} (hc : ReachE (scX P) tie P c)
    (hnf : ¬ (scX P).FullM P.toProgram c.G) (hbl : ¬ ∃ c₁, StepE (scX P) tie P c c₁) :
    ∃ r e r' w' x s, (scX P).nextE P c.G = some e ∧ P.Mate c.G r e ∧ r.IsReadOf x ∧
      e.IsWriteOf x ∧ c.G.mrf r = some s ∧ P.RMW c.G r' w' ∧ r'.IsReadOf x ∧ w'.IsWriteOf x ∧
      c.G.mrf r' = some s ∧ c.G.ImmCo x s w' := by
  by_contra hne
  have hi := hc.sound
  obtain ⟨c₁, hs₁, -⟩ := hc.exists_stepE (scX_extensible P) hnf fun r e x s hn hm hx hs _ =>
    scX_place P hi.wf hi.exec hi.cons hm hx hs fun ⟨r', w', h1, h2, h3, h4⟩ =>
      hne ⟨r, e, r', w', x, s, hn, hm, hm.readOf hi.exec hx, hx, hs, h1, h1.readOf hi.exec h3, h3,
        h2, h4⟩
  exact hbl ⟨c₁, hs₁⟩

end Mixed.Pf

#print axioms Mixed.Pf.ReachE.exists_stepE
#print axioms Mixed.Pf.stepE_wf
#print axioms Mixed.Pf.reaches_fullE
#print axioms Mixed.Pf.blocked_of_fruitlessE
#print axioms Mixed.Pf.collision_of_blockedE
#print axioms Mixed.Pf.collision_of_blocked_scX
#print axioms Mixed.Pf.ReachN.exists_stepN
#print axioms Mixed.Pf.reaches_fullN
#print axioms Mixed.Pf.blocked_of_fruitlessN
#print axioms Mixed.Pf.collision_of_blockedN
