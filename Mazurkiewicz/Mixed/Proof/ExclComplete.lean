import Mazurkiewicz.Mixed.Proof.ExclSC
import Mazurkiewicz.Mixed.Proof.Forcing

/-!
# Mixed with exclusive accesses: completeness

The search with the scheduler `nextE` is an instance of the search over a scheduler contract
(`StepN`, `GetNextN`, `prodSeq_existsN`). Completeness needs, beyond the contract, the
consistency of the deferral targets (`DeferCons`) and an invariant of the reached configurations
(`JPres`). Here the invariant is `PairOrd ∧ PendOrd`, and the deferral targets are consistent by
the write clauses: the canonical step that adds the deferred event `e` from the consistent
current target `X` adds, if `e` is the write of a prospective pair `(q, e)`, a write whose read
reads the `co`-last write of `X`.

The order of construction: `X` is consistent by the loop invariant; the successor `Y` of `X` by
the canonical step of `e` is built from `X` alone (`Replay.pre`, without consistency); the
prospective pair `(q, e)` of `X` is a prospective pair of `c` (`XProg.Mate.of_prefix`); its read
`q` is not in `G_p` (`base_mate_excl`, which uses only `c`, `X` and `G_p`); so `q` is listed in
`A`; by `PendOrd` of `c`, nothing is listed after `q`, so `q` reads the `co`-last write of `X`;
only then the write clause gives the consistency of `Y`.

The argument uses the scheduler only through the mate rule, so it holds for every scheduler with
the mate rule: `jPresN`, `deferConsN`, `SchedE.complete`; `jPresE`, `deferConsE` are their
instances.
-/

namespace Mixed.Pf

open Relation

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-! ### List positions -/

theorem List.before_append_cons {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {a b : α}
    (ha : a ∉ l₁) (hb : b ∉ l₁) (hb₂ : b ∈ l₂) (hab : a ≠ b) : (l₁ ++ a :: l₂).Before a b := by
  refine ⟨by simp, by simp [hb₂], ?_⟩
  rw [_root_.List.idxOf_append_of_notMem ha, _root_.List.idxOf_append_of_notMem hb,
    _root_.List.idxOf_cons_self, _root_.List.idxOf_cons_ne _ hab]
  omega

theorem List.before_mem_append_cons {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {a b : α}
    (ha : a ∈ l₁) (hb : b ∉ l₁) : (l₁ ++ b :: l₂).Before a b := by
  refine ⟨by simp [ha], by simp, ?_⟩
  rw [_root_.List.idxOf_append_of_mem ha, _root_.List.idxOf_append_of_notMem hb]
  have := _root_.List.idxOf_lt_length_of_mem ha
  omega

/-! ### Traces and prospective pairs below a prefix -/

/-- The traces of a prefix agree with those of the larger graph up to the count of the prefix. -/
theorem Graph.IsPrefixOf.traceBefore_eq {G X : Graph Q} (hG : G.Wf) (hX : X.Wf)
    (hp : G.IsPrefixOf X) {μ : Loc → Val} {t : Tid} {i : ℕ} (hi : i ≤ G.cnt t) :
    G.traceBefore μ t i = X.traceBefore μ t i := by
  refine traceBefore_congr_thread fun y hyt hyi => ⟨⟨fun h => hp.events_subset h, fun hy => ?_⟩,
    fun hy => ⟨hp.rf_eq hy, hp.mrf_eq hy, hp.nd_eq hy⟩⟩
  obtain ⟨y', hy', hy't, hy'i⟩ := (hG.exists_idx_iff t y.idx).mpr (by omega)
  rw [hX.idx_inj y hy y' (hp.events_subset hy') (hyt.trans hy't.symm) hy'i.symm]
  exact hy'

variable {M : ModelX Q} {P : XProg Q} {tie : Tie Q}

/-- A prospective pair of a graph above `G` whose write is the next event of its thread in `G` is
a prospective pair of `G`. -/
theorem XProg.Mate.of_prefix {G X : Graph Q} (hG : G.Wf) (hX : X.Wf) (hp : G.IsPrefixOf X)
    {q e : Ev Q} (hn : P.nextEv G e.tid = some e) (hm : P.Mate X q e) : P.Mate G q e := by
  obtain ⟨hqX, hRd, hXq, hth, hnX, hi, hW, hf⟩ := hm
  have ht : e.tid = q.tid := nextEv_tid hnX
  have hcX : X.cnt e.tid = e.idx := (P.idx_of_nextEv hnX).symm
  have hcG : G.cnt e.tid = e.idx := (P.idx_of_nextEv hn).symm
  have hq : q ∈ G.events := by
    obtain ⟨y, hy, hyt, hyi⟩ := (hG.exists_idx_iff q.tid q.idx).mpr (by rw [← ht, hcG]; omega)
    rw [← hX.idx_inj y (hp.events_subset hy) q hqX hyt hyi]
    exact hy
  refine ⟨hq, hRd, ?_, hth, by rw [← ht]; exact hn, hi, hW, ?_⟩
  · unfold XProg.IsEx
    rw [hp.traceBefore_eq hG hX (by rw [← ht, hcG]; omega)]
    exact hXq
  · have h1 : G.trace P.init e.tid = X.trace P.init e.tid := by
      change G.traceBefore P.init e.tid (G.cnt e.tid) = X.traceBefore P.init e.tid (X.cnt e.tid)
      rw [hcX]
      rw [hcG]
      exact hp.traceBefore_eq hG hX (le_of_eq hcG.symm)
    rw [h1]
    exact hf

/-- An exclusive next write is the write of a prospective pair (`Condpor.XProgram.exists_mate`). -/
theorem XProg.exists_mate {G : Graph Q} (hG : G.Wf) (hE : P.Exec G) {e : Ev Q}
    (hn : P.nextEv G e.tid = some e) (hW : e.IsWrite)
    (hex : P.ex e.tid (G.trace P.init e.tid) = true) : ∃ q, P.Mate G q e := by
  have hidx := P.idx_of_nextEv hn
  obtain ⟨x, hx⟩ := hW.exists_loc
  obtain ⟨v, hv⟩ := hx
  have hl : P.step e.tid (G.trace P.init e.tid) = some e.lab := by
    have h := hn
    unfold Program.nextEv at h
    obtain ⟨l, hl, hle⟩ := Option.map_eq_some_iff.mp h
    have hel : e.lab = l := by rw [← hle]
    rw [hel]
    exact hl
  rw [hv] at hl
  obtain ⟨u₀, a, hu, hex₀, hs0⟩ := P.ex_write e.tid _ x v hex hl
  have hpos : 0 < G.cnt e.tid := by
    rcases Nat.eq_zero_or_pos (G.cnt e.tid) with h0 | h0
    · have : G.trace P.init e.tid = [] := by
        unfold Graph.trace Graph.traceBefore
        rw [h0]
        rfl
      rw [this] at hu
      simp at hu
    · exact h0
  obtain ⟨q, hq, hqt, hqi⟩ := (hG.exists_idx_iff e.tid (G.cnt e.tid - 1)).mpr (by omega)
  have htr : G.trace P.init e.tid =
      G.traceBefore P.init e.tid (G.cnt e.tid - 1) ++
        [G.retAt P.init e.tid (G.cnt e.tid - 1)] := by
    have hc1 : G.cnt e.tid = (G.cnt e.tid - 1) + 1 := by omega
    unfold Graph.trace Graph.traceBefore
    conv_lhs => rw [hc1]
    rw [List.range_succ, List.map_append, List.map_singleton]
  rw [htr] at hu
  obtain ⟨h1, -⟩ := List.append_inj' hu rfl
  have hlq := hE q hq
  rw [hqt, hqi, h1, hs0] at hlq
  have hqr : q.IsRead := by
    have : q.IsReadOf x := (Option.some.inj hlq).symm
    exact this.isRead
  refine ⟨q, hq, hqr, ?_, ?_, by rw [hqt]; exact hn, by omega, hW, hex⟩
  · unfold XProg.IsEx
    rw [hqt, hqi, h1]
    exact hex₀
  · rw [hqt]
    exact tid_mem_of_nextEv hG hE hn

/-! ### Canonical replay of pairs -/

/-- **The write premise of canonical replay** (`Canon.cons`, which uses `ext_write`): a canonical
step is consistent if, when it adds the write of a prospective pair, the read of the pair reads
the `co`-last write. -/
theorem canonStep_consE (hT : TieQ9E M tie) (hM : ExtensibleE P M) {G G' : Graph Q}
    (hG : M.cons G) (hE : P.Exec G) {e : Ev Q} (hs : CanonStep tie P.toProgram G e G')
    (hex : ∀ q x, P.Mate G q e → e.IsWriteOf x → G.mrf q = some (G.maxWrite x)) :
    M.cons G' := by
  obtain ⟨hn, src, msrc, out, hc, rfl⟩ := hs
  have hGw := M.wf _ hG
  refine hc.consN hT hG (P.idx_of_nextEv hn) fun hW => ?_
  obtain ⟨x, hx⟩ := hW.exists_loc
  by_cases hf : P.ex e.tid (G.trace P.init e.tid) = true
  · obtain ⟨q, hq⟩ := XProg.exists_mate hGw hE hn hW hf
    exact hM.ext_wex G q e x hGw hE hG hq hx (hex q x hq hx)
  · exact hM.ext_write G e x hGw hE hG hn hx (by simpa using hf)

/-- **Consistency along a canonical replay** (`Replay.pfx` without `ext_write`): by
`canonStep_consE` at each step, given the last-source condition. -/
theorem replay_consE (hT : TieQ9E M tie) (hM : ExtensibleE P M) {G Y : Graph Q} (hG : M.cons G)
    (hE : P.Exec G) {l : List (Ev Q)} (h : Replay tie P.toProgram G l Y)
    (hl : ReplayLastSrc tie P G l) : M.cons Y := by
  induction h with
  | nil => exact hG
  | @cons G G₁ G' e l hs _ ih =>
    have hc₁ := canonStep_consE hT hM hG hE hs fun q x hq hx => hl [] e l G rfl (.nil G) q x hq hx
    obtain ⟨-, hE₁, -⟩ := hs.pre hT (M.wf _ hG) hE
    exact ih hc₁ hE₁ fun l₁ m l₂ Z heq hr =>
      hl (e :: l₁) m l₂ Z (by rw [heq]; rfl) (.cons hs hr)

/-- In a canonical replay a listed read reads the `co`-last write of the graph it is added to; if
it is the last listed event, that is the `co`-last write of the result. -/
theorem Replay.mrf_read {R : Program Q} (hT : TieQ9E M tie) {G X : Graph Q} (hG : G.Wf)
    (hE : R.Exec G) {l₁ l₂ : List (Ev Q)} {q : Ev Q} {x : Loc}
    (h : Replay tie R G (l₁ ++ q :: l₂) X) (hq : q.IsReadOf x) :
    ∃ Z, Replay tie R G l₁ Z ∧ X.mrf q = some (Z.maxWrite x) ∧
      (l₂ = [] → X.maxWrite x = Z.maxWrite x) := by
  obtain ⟨Z, h₁, h₂⟩ := Replay.split h
  obtain ⟨hZw, hZE, -⟩ := Replay.pre hT hG hE h₁
  cases h₂ with
  | cons hs hr =>
    obtain ⟨hZqw, hZqE, -⟩ := hs.pre hT hZw hZE
    obtain ⟨-, src, msrc, out, hc, rfl⟩ := hs
    obtain ⟨-, ⟨x', hx', rfl⟩, -⟩ := hc.read hq.isRead
    have hxx := hq.loc_eq hx'
    subst hxx
    obtain ⟨-, -, hpre⟩ := Replay.pre hT hZqw hZqE hr
    have hqm : q ∈ (Z.add q src (some (Z.maxWrite x)) out).events := by simp
    refine ⟨Z, h₁, ?_, fun hl₂ => ?_⟩
    · rw [← hpre.mrf_eq hqm]
      simp
    · subst hl₂
      cases hr
      unfold Graph.maxWrite
      rw [Graph.add_co, if_neg (fun h => hq.not_isWrite h.isWrite)]

/-! ### The deferral targets are consistent -/

/-- The invariant of the reached configurations used by completeness. -/
def GoodE (P : XProg Q) (c : Config Q) : Prop := c.PairOrd P ∧ c.PendOrd P

/-- `StepE` is the search for the scheduler `nextE`. -/
theorem stepE_iff_stepN {c c' : Config Q} : StepE M tie P c c' ↔ StepN M tie (M.nextE P) c c' := by
  constructor
  · intro h
    cases h with
    | nr h => exact .nr h
    | nrW h1 h2 h3 h4 => exact .nrW h1 h2 h3 h4
    | revS h1 h2 h3 h4 => exact .revS h1 h2 h3 h4
    | revW h1 h2 h3 h4 h5 => exact .revW h1 h2 h3 h4 h5
  · intro h
    cases h with
    | nr h => exact .nr h
    | nrW h1 h2 h3 h4 => exact .nrW h1 h2 h3 h4
    | revS h1 h2 h3 h4 => exact .revS h1 h2 h3 h4
    | revW h1 h2 h3 h4 h5 => exact .revW h1 h2 h3 h4 h5

/-- The invariant `GoodE` is preserved by the steps of the search for every scheduler with the
mate rule. -/
theorem jPresN {next : Graph Q → Option (Ev Q)} (hσ : SchedE M P next) :
    JPres M tie P.toProgram next (GoodE P) :=
  fun _ _ ha hJ hs => hs.pairOrd_pendOrd hσ ha hJ.1 hJ.2

theorem jPresE : JPres M tie P.toProgram (M.nextE P) (GoodE P) :=
  fun _ _ ha hJ hs => (stepE_iff_stepN.mpr hs).pairOrd_pendOrd ha hJ.1 hJ.2

/-- **The deferral targets of a scheduler with the mate rule are consistent.** See the module
documentation for the order of construction (there for `nextE`). -/
theorem deferConsN {next : Graph Q → Option (Ev Q)} (hσ : SchedE M P next) (hT : TieQ9E M tie)
    (hM : ExtensibleE P M) :
    DeferCons M tie P.toProgram next (GoodE P) := by
  intro c₀ c Gt X Y r₀ p₀ e A hx hI hn heGp hes hY
  have hXr := maxCompletion_replay hI.mc
  have hGpw : (prefixExt c₀.G Gt p₀).Wf := hx.gp_right.wf
  have hGpE : P.Exec (prefixExt c₀.G Gt p₀) := hx.gp_right.exec
  obtain ⟨Z, hZ, hZY⟩ := Replay.split hY
  rw [replay_detN hT hGpw hZ hXr] at hZY
  cases hZY with
  | cons hs hr =>
    cases hr
    refine canonStep_consE hT hM hI.pfx.cons' hI.pfx.exec' hs fun q x hq hxw => ?_
    have hcw := hI.inv.wf
    have hXw := hI.pfx.wf'
    have hcX := hI.pfx.pre
    have hne := (hσ.schedSel.nextEv_of_next hn).1
    have hmc : P.Mate c.G q e := hq.of_prefix hcw hXw hcX hne
    have hqc : q ∈ c.G.events := hmc.1
    -- the read of the pair is not in `G_p`
    have hqA : q ∈ A := by
      rcases hI.mem_X.mp hq.1 with h | h
      · exact (base_mate_exclN hσ hx.dom.next
          (fun h' => hx.cons_kind.elim (fun h'' => h'.not_isRecv h'')
            (fun h'' => h''.not_isWrite h'))
          hx.dom.inv.wf hx.dom.inv.exec hx.dom.pfx.wf' hx.dom.pfx.exec' hx.dom.pfx.pre hcw hI.base
          hXw (hI.gp_pfx hT hx).pre hcX h hmc hes heGp).elim
      · exact h
    -- nothing is listed after it
    obtain ⟨A₁, A₂, hA⟩ := List.append_of_mem hqA
    have hxr : q.IsReadOf x := hq.readOf hI.pfx.exec' hxw
    have hXr' := hXr
    rw [hA] at hXr'
    obtain ⟨Zq, hZq, hmrf, hlast⟩ := Replay.mrf_read hT hGpw hGpE hXr' hxr
    have hnd : (A₁ ++ q :: A₂).Nodup := hA ▸ hI.nodup
    have hdis := _root_.List.disjoint_of_nodup_append hnd
    have hq₁ : q ∉ A₁ := fun h => hdis h _root_.List.mem_cons_self
    suffices hA₂ : A₂ = [] by rw [hmrf, hlast hA₂]
    by_contra hne₂
    obtain ⟨y, hy₂⟩ := _root_.List.exists_mem_of_ne_nil A₂ hne₂
    have hy₁ : y ∉ A₁ := fun h => hdis h (_root_.List.mem_cons_of_mem _ hy₂)
    have hqy : q ≠ y := fun h =>
      (_root_.List.nodup_cons.mp hnd.of_append_right).1 (h ▸ hy₂)
    have hyA : y ∈ A := by rw [hA]; simp [hy₂]
    have hbc : c.order.Before q y := by
      have : (c.order.filter fun z => decide (z ∈ A)).Before q y := by
        rw [hI.filt, hA]
        exact List.before_append_cons hq₁ hy₁ hy₂ hqy
      exact (_root_.List.before_filter_iff.mp this).1
    have hyc := hI.sub y hyA
    have hpos : c.pos q < c.pos y := hbc.2.2
    rcases (hI.good.2 q e hmc).2 with hl | ⟨w₀, hl, hmw, hpw⟩
    · have := Config.pos_lt_of_getLast? hI.inv hl hyc hqy.symm
      omega
    · have hXm : X.mrf q = some (.w w₀) := by rw [← hcX.mrf_eq hqc]; exact hmw
      rw [hmrf] at hXm
      have hw₀Zq : w₀ ∈ Zq.events := by
        have h2 := Graph.maxWrite_eq_w.mp (Option.some.inj hXm)
        exact (Replay.pre hT hGpw hGpE hZq).1.supp.2 x w₀ (_root_.List.mem_of_getLast? h2)
      rw [hZq.events, Finset.mem_union, _root_.List.mem_toFinset] at hw₀Zq
      rcases hw₀Zq with hw | hw
      · -- the source is in `G_p`, so `y`, causally before it, is in `G_p`
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp (hpw y hyc hpos) with h | h
        · exact hI.disj y hyA (h ▸ hw)
        · have h' : (prefixExt c₀.G Gt p₀).porf y w₀ :=
            ((hI.gp_pfx hT hx).pre.porf_iff hw).mpr (hcX.porf_le h)
          exact hI.disj y hyA (hGpw.mem_of_porf h').1
      · -- the source is listed before `q`, but it is the last inserted event
        have hb : c.order.Before w₀ q := by
          have : (c.order.filter fun z => decide (z ∈ A)).Before w₀ q := by
            rw [hI.filt, hA]
            exact List.before_mem_append_cons hw hq₁
          exact (_root_.List.before_filter_iff.mp this).1
        have h3 := Config.pos_lt_of_getLast? hI.inv hl hqc hb.ne.symm
        have h4 : c.pos w₀ < c.pos q := hb.2.2
        omega

/-- **The deferral targets of `nextE` are consistent.** See the module documentation for the
order of construction. -/
theorem deferConsE (hT : TieQ9E M tie) (hM : ExtensibleE P M) :
    DeferCons M tie P.toProgram (M.nextE P) (GoodE P) :=
  deferConsN (schedE_nextE M P) hT hM

/-! ### The scheduler interface -/

section Sched

variable {R : Program Q} {next : Graph Q → Option (Ev Q)}

/-- `StepX` is the search for `M.toX` and the scheduler `M.nextP`. -/
theorem stepX_iff_stepN (M : Model Q) {c c' : Config Q} :
    StepX M tie R c c' ↔ StepN M.toX tie (M.nextP R) c c' := by
  constructor
  · intro h
    cases h with
    | nr h => exact .nr h
    | nrW h1 h2 h3 h4 => exact .nrW h1 h2 h3 h4
    | revS h1 h2 h3 h4 => exact .revS h1 h2 h3 h4
    | revW h1 h2 h3 h4 h5 => exact .revW h1 h2 h3 h4 h5
  · intro h
    cases h with
    | nr h => exact .nr h
    | nrW h1 h2 h3 h4 => exact .nrW h1 h2 h3 h4
    | revS h1 h2 h3 h4 => exact .revS h1 h2 h3 h4
    | revW h1 h2 h3 h4 h5 => exact .revW h1 h2 h3 h4 h5

end Sched

/-! ### Completeness -/

theorem reachE_of_reachN {c : Config Q}
    (h : ReflTransGen (StepN M tie (M.nextE P)) Config.init c) : ReachE M tie P c := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ReflTransGen.tail ih (stepE_iff_stepN.mpr h)

/-- **Completeness** (`completeX`, `Condpor.Rmw.complete`): for a bounded program and a model with
the write clauses, every graph of the semantics is the graph of a reached configuration without
next event. -/
theorem completeE (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n) (hM : ExtensibleE P M)
    {G : Graph Q} (hG : M.SemE P.toProgram G) :
    ∃ c, ReachE M tie P c ∧ c.G = G ∧ M.nextE P c.G = none := by
  obtain ⟨-, hE, hc, hf⟩ := hG
  have hgood : GoodE P (Config.init : Config Q) :=
    ReachE.pairOrd_pendOrd (M := M) (tie := tie) (P := P) ReflTransGen.refl
  obtain ⟨S, c', -, h2, h3⟩ := prodSeq_existsN schedSel_nextE jPresE (deferConsE hT hM) hT hb hf
    _ Config.init rfl Config.InvE.init hgood
    (Pfx.of_isPrefixOf hc hE (Graph.empty_isPrefixOf G))
  have hR : ReflTransGen (StepN M tie (M.nextE P)) Config.init c' := h2.reachN .refl
  have hR' := reachE_of_reachN hR
  refine ⟨c', hR', h3, ?_⟩
  rw [h3]
  exact nextE_eq_none_iff.mpr hf

/-- **Completeness for every scheduler with the mate rule**: for a bounded program and a model
with the write clauses, every graph of the semantics is the graph of a reached configuration
without next event. -/
theorem SchedE.complete {next : Graph Q → Option (Ev Q)} (hσ : SchedE M P next)
    (hT : TieQ9E M tie) {n : ℕ} (hb : P.Bounded n) (hM : ExtensibleE P M) {G : Graph Q}
    (hG : M.SemE P.toProgram G) : ∃ c, ReachN M tie next c ∧ c.G = G ∧ next c.G = none := by
  obtain ⟨-, hE, hc, hf⟩ := hG
  have hgood : GoodE P (Config.init : Config Q) :=
    ReachN.pairOrd_pendOrd (tie := tie) hσ ReflTransGen.refl
  obtain ⟨S, c', -, h2, h3⟩ := prodSeq_existsN hσ.schedSel (jPresN hσ) (deferConsN hσ hT hM) hT
    hb hf _ Config.init rfl Config.InvE.init hgood
    (Pfx.of_isPrefixOf hc hE (Graph.empty_isPrefixOf G))
  refine ⟨c', h2.reachN .refl, h3, ?_⟩
  rw [h3]
  exact (hσ.none_iff G).mpr hf

end Mixed.Pf

#print axioms Mixed.Pf.base_mate_excl
#print axioms Mixed.Pf.canonStep_consE
#print axioms Mixed.Pf.replay_consE
#print axioms Mixed.Pf.deferConsE
#print axioms Mixed.Pf.completeE
#print axioms Mixed.Pf.SchedE.complete
