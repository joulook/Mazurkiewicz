import Mazurkiewicz.Mixed.Proof.GetNext
import Mazurkiewicz.Mixed.Proof.Del

/-!
# Mixed: the specification of `GetNext` and its proof obligations

Mirrors `Must/GetNextSpec.lean` (`CallDom`, `CallSpec`, `Ctx`, `LoopInv`) and `Must/GetNextRev.lean`
(`del_iff`, `base_eq`, `delList_eq`): the availability lemma, `exists_avail_of_sPfx`, the
obligations `DelHyp` (a)–(i) from the loop invariant and the two break facts, the identification
of the replay base with `G_p` (`LoopInv.mem_base_eq`), Q7 (`exists_src_iff`), `availM_stable` and
Case 1 (`case1_existsX`). The totality of `GetNext`, completeness and optimality are in
`Total.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : ModelX Q} {P : Program Q} {tie : Tie Q} {next : Graph Q → Option (Ev Q)}
  {pend : Graph Q → Ev Q → Prop} {J : Config Q → Prop}

/-! ### Availability -/

theorem tid_mem_of_nextEv {G : Graph Q} (hG : G.Wf) (hE : P.Exec G) {t : Tid} {e : Ev Q}
    (hn : P.nextEv G t = some e) : t ∈ P.threads := by
  by_contra ht
  unfold Program.nextEv at hn
  obtain ⟨l, hl, -⟩ := Option.map_eq_some_iff.mp hn
  rcases Nat.eq_zero_or_pos (G.cnt t) with h0 | hpos
  · simp [trace, h0, traceBefore, P.step_none _ ht] at hl
  · obtain ⟨y, hy, hyt, hyi⟩ := (hG.exists_idx_iff t 0).mpr hpos
    have := hE y hy
    rw [hyt, hyi] at this
    simp [traceBefore, P.step_none _ ht] at this

/-- An event `x` of `Gt` that is the next event of its thread in `X ⊑ Gt`, all of whose causal
steps in `Gt` come from `X`, is available in `X` (half of Must's `Pfx.step_of_next`). -/
theorem Pfx.avail_of_next {X Gt : Graph Q} (hX : Pfx M P X Gt) {x : Ev Q} (hx : x ∈ Gt.events)
    (hn : P.nextEv X x.tid = some x) (hst : ∀ a, Gt.porfStep a x → a ∈ X.events) :
    x ∈ M.availM P X := by
  have hGt := hX.wf'
  refine M.mem_availM_iff'.mpr ⟨x.tid, tid_mem_of_nextEv hX.wf hX.exec hn, hn, ?_⟩
  by_cases hB : x.IsRecvB
  · right
    have hR := hB.isRecv
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ((hGt.rf_isSome x).mpr ⟨hx, hR⟩)
    cases y with
    | bot => exact absurd (hGt.rf_bot x hy) (Ev.not_isRecvB_of_isRecvNB · hB)
    | snd s =>
      refine ⟨s, (Graph.mem_S _).mpr ⟨hst s (Or.inr (Or.inl ⟨hx, hy⟩)),
        (hGt.rf_match _ _ hy).isSend⟩, ?_⟩
      have hxX : x ∉ X.events := hX.wf.not_mem_of_idx_eq_cnt (P.idx_of_nextEv hn)
      have heq := hX.add_eq hx hxX (fun h => h.not_isRecv hR)
      have hc := (hX.pfx_insert hst).cons
      rw [← heq, hy] at hc
      have hm : Gt.mrf x = none := by
        cases h : Gt.mrf x with
        | none => rfl
        | some m =>
          have := ((hGt.mrf_isSome x).mp (by simp [h])).2
          exact absurd hR (Ev.IsRead.not_isRecv this)
      have hd : Gt.nd x = none := by
        cases h : Gt.nd x with
        | none => rfl
        | some v =>
          have := ((hGt.nd_isSome x).mp (by simp [h])).2
          exact absurd this hR.not_isND
      rw [hm, hd] at hc
      exact hc
  · exact Or.inl hB

/-- `G ⊏ F` has an available event that is an event of `F` (Must's `exists_avail_of_sPfx`). -/
theorem exists_avail_of_sPfx {G F : Graph Q} (h : SPfx M P G F) :
    ∃ y ∈ F.events, y ∉ G.events ∧ y ∈ M.availM P G := by
  have hp := h.1
  have hF := hp.wf'
  obtain ⟨-, x, hxF, hxG⟩ := sPfx_iff_exists.mp h
  obtain ⟨y, hyU, hmin⟩ := Must.exists_min_of_strict (F.events \ G.events) (fun a b => F.porf a b)
    (fun a _ => hF.porf_irrefl a) (fun _ _ _ _ _ _ h1 h2 => TransGen.trans h1 h2)
    ⟨x, Finset.mem_sdiff.mpr ⟨hxF, hxG⟩⟩
  obtain ⟨hyF, hyG⟩ := Finset.mem_sdiff.mp hyU
  have hpre : ∀ a, F.porf a y → a ∈ G.events := fun a ha => by
    by_contra haG
    exact hmin a (Finset.mem_sdiff.mpr ⟨(hF.mem_of_porf ha).1, haG⟩) ha
  have hn : P.nextEv G y.tid = some y := by
    rw [hp.eq_restrict]
    refine nextEv_restrict hF hp.exec' hyF hyG (fun a ha => hpre a (TransGen.single (Or.inl ha)))
      (fun b hb hpo => hyG ?_)
    have := (closed_iff_porf F G.events).mp hp.closed (TransGen.single (Or.inl hpo))
      (Finset.mem_inter.mpr ⟨hpo.2.1, hb⟩)
    exact (Finset.mem_inter.mp this).2
  exact ⟨y, hyF, hyG, hp.avail_of_next hyF hn fun a ha => hpre a (TransGen.single ha)⟩

theorem nextP_isSome_of_mem {M : Model Q} {G : Graph Q} {y : Ev Q} (h : y ∈ M.availM P G) :
    ∃ e, M.nextP P G = some e := by
  unfold Model.nextP
  cases hl : M.availM P G with
  | nil => rw [hl] at h; exact absurd h List.not_mem_nil
  | cons a l => exact ⟨a, rfl⟩

/-! ### The domain and the specification of `GetNext` (Must's `GetNextSpec`) -/

/-- The domain of `GetNext(c.G, Gt)` (Must's `CallDom`), for the scheduler `next`, with a
configuration invariant `J` preserved by the steps. -/
structure CallDomN (M : ModelX Q) (P : Program Q) (next : Graph Q → Option (Ev Q))
    (J : Config Q → Prop) (c : Config Q) (Gt : Graph Q) (e : Ev Q) : Prop where
  inv : c.InvE M P
  pfx : Pfx M P c.G Gt
  next : next c.G = some e
  mem : e ∈ Gt.events
  good : J c
  nev : P.nextEv c.G e.tid = some e

/-- The specification of `GetNext(c.G, Gt)` (Must's `CallSpec`), for the scheduler `next`. -/
structure CallSpecN (M : ModelX Q) (tie : Tie Q) (P : Program Q) (next : Graph Q → Option (Ev Q))
    (c : Config Q) (Gt : Graph Q) (e : Ev Q) (S : List (Config Q)) (c' : Config Q) : Prop where
  path : StepSeqN M tie next c S c'
  pfx : Pfx M P c'.G Gt
  spfx : SPfx M P c.G c'.G
  mem : e ∈ c'.G.events
  ord : c.order ++ [e] <+: c'.order
  keep : ∀ d ∈ S, c.order ++ [e] <+: d.order ∧ c.G.IsPrefixOf d.G

/-- Case 2 of `GetNext(c₀.G, Gt)`: `r₀ = next(G_s)` reads the producer `p₀ ∉ G_s` (a send for a
receive, a write for a read) in `G_t` (Must's `Ctx`). -/
structure CtxN (M : ModelX Q) (P : Program Q) (next : Graph Q → Option (Ev Q))
    (J : Config Q → Prop) (c₀ : Config Q) (Gt : Graph Q) (r₀ p₀ : Ev Q) : Prop where
  dom : CallDomN M P next J c₀ Gt r₀
  src : Gt.rf r₀ = some (.snd p₀) ∨ Gt.mrf r₀ = some (.w p₀)
  nmem : p₀ ∉ c₀.G.events

/-- The loop invariant (Must's `LoopInv`), with `G_p = PrefixExtension(G_s, G_t, p₀)`. -/
structure LoopInvN (M : ModelX Q) (tie : Tie Q) (P : Program Q) (J : Config Q → Prop)
    (c₀ : Config Q) (Gt : Graph Q) (r₀ p₀ : Ev Q) (c : Config Q) (A : List (Ev Q)) (X : Graph Q) :
    Prop where
  inv : c.InvE M P
  mc : maxCompletion tie P (prefixExt c₀.G Gt p₀) A = some X
  pfx : Pfx M P c.G X
  head : ∃ A', A = r₀ :: A'
  nodup : A.Nodup
  sub : ∀ x ∈ A, x ∈ c.G.events
  disj : ∀ x ∈ A, x ∉ (prefixExt c₀.G Gt p₀).events
  np₀ : p₀ ∉ c.G.events
  ord : c₀.order ++ [r₀] <+: c.order
  filt : c.order.filter (fun x => decide (x ∈ A)) = A
  base : c₀.G.IsPrefixOf c.G
  good : J c

/-- `CallDomN` for the scheduler `nextP`. -/
abbrev CallDom (M : Model Q) (P : Program Q) (c : Config Q) (Gt : Graph Q) (e : Ev Q) : Prop :=
  CallDomN M.toModelX P (M.nextP P) (fun _ => True) c Gt e

/-- `CallSpecN` for the scheduler `nextP`. -/
abbrev CallSpec (M : Model Q) (tie : Tie Q) (P : Program Q) (c : Config Q) (Gt : Graph Q)
    (e : Ev Q) (S : List (Config Q)) (c' : Config Q) : Prop :=
  CallSpecN M.toModelX tie P (M.nextP P) c Gt e S c'

/-- `CtxN` for the scheduler `nextP`. -/
abbrev Ctx (M : Model Q) (P : Program Q) (c₀ : Config Q) (Gt : Graph Q) (r₀ p₀ : Ev Q) : Prop :=
  CtxN M.toModelX P (M.nextP P) (fun _ => True) c₀ Gt r₀ p₀

/-- `LoopInvN` for the scheduler `nextP`. -/
abbrev LoopInv (M : Model Q) (tie : Tie Q) (P : Program Q) (c₀ : Config Q) (Gt : Graph Q)
    (r₀ p₀ : Ev Q) (c : Config Q) (A : List (Ev Q)) (X : Graph Q) : Prop :=
  LoopInvN M.toModelX tie P (fun _ => True) c₀ Gt r₀ p₀ c A X

/-- The events of a canonical replay (Must's `Replay.events`). -/
theorem Replay.events {G X : Graph Q} {A : List (Ev Q)} (h : Replay tie P G A X) :
    X.events = G.events ∪ A.toFinset := by
  induction h with
  | nil => simp
  | cons hs _ ih =>
    obtain ⟨-, src, msrc, out, -, rfl⟩ := hs
    rw [ih, add_events, List.toFinset_cons]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

namespace LoopInvN

variable {c₀ c : Config Q} {Gt X : Graph Q} {r₀ p₀ : Ev Q} {A : List (Ev Q)}

theorem mem_X (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X) {x : Ev Q} :
    x ∈ X.events ↔ x ∈ (prefixExt c₀.G Gt p₀).events ∨ x ∈ A := by
  rw [(maxCompletion_replay hI.mc).events, Finset.mem_union, List.mem_toFinset]

/-- **The obligations `DelHyp` (a)–(i)** from the loop
invariant at the break (`next(c) = p₀`) and the two break facts of Must's `GetNextRev`
(`brk_porf`: a causal predecessor of `p₀` in `H` is in `G_p`; `brk_porf'` with the break graph
`c.G = X`: an event of `c` outside `G_s` and `A` is causally before `p₀` in `H`). -/
theorem delHyp (hx : CtxN M P next J c₀ Gt r₀ p₀) (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X)
    (hporf : ∀ x, (c.add p₀ none none none).G.porf x p₀ → x ∈ (prefixExt c₀.G Gt p₀).events)
    (hporf' : ∀ x ∈ c.G.events, x ∉ c₀.order → x ∉ A → (c.add p₀ none none none).G.porf x p₀) :
    DelHyp c c₀.order A r₀ p₀ where
  ne := hI.np₀
  ord := hI.ord
  head := hI.head
  nodup := hI.nodup
  sub := hI.sub
  filt := hI.filt
  disj := fun x hxA hxo => hI.disj x hxA
    ((hx.dom.pfx.prefixExt_left p₀).events_subset ((hx.dom.inv.mem x).mp hxo))
  np := fun x hxA h => hI.disj x hxA (hporf x h)
  porf := hporf'

/-- **The replay base is `G_p`** (Must's `base_eq`): with `c.G = X` at the break, the base
`K = H.E \ (Deleted ∪ {r₀, p₀})` of the revisit of `r₀` by `p₀` is `G_p.E`. -/
theorem mem_base_eq (hx : CtxN M P next J c₀ Gt r₀ p₀) (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X)
    (hcX : c.G = X)
    (hporf : ∀ x, (c.add p₀ none none none).G.porf x p₀ → x ∈ (prefixExt c₀.G Gt p₀).events)
    (hporf' : ∀ x ∈ c.G.events, x ∉ c₀.order → x ∉ A → (c.add p₀ none none none).G.porf x p₀)
    {x : Ev Q} :
    x ∈ (c.add p₀ none none none).base r₀ p₀ ↔ x ∈ (prefixExt c₀.G Gt p₀).events := by
  rw [(hI.delHyp hx hporf hporf').mem_base hI.inv, hcX, hI.mem_X]
  constructor
  · rintro ⟨h | h, hxA⟩
    · exact h
    · exact absurd h hxA
  · intro h
    exact ⟨Or.inl h, fun hxA => hI.disj x hxA h⟩

/-- `r₀ :: delList = A` (Must's `delList_eq`), under the same hypotheses. -/
theorem delList_eq (hx : CtxN M P next J c₀ Gt r₀ p₀) (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X)
    (hporf : ∀ x, (c.add p₀ none none none).G.porf x p₀ → x ∈ (prefixExt c₀.G Gt p₀).events)
    (hporf' : ∀ x ∈ c.G.events, x ∉ c₀.order → x ∉ A → (c.add p₀ none none none).G.porf x p₀) :
    r₀ :: (c.add p₀ none none none).delList r₀ p₀ = A :=
  (hI.delHyp hx hporf hporf').delList_eq hI.inv

/-- **`case2_readers_orderX`** (the loop half): a reader `q` of the write `p₀` in
`G_t` that has been added during the loop is deferred (`q ∈ A`); at the break, with the two
break facts, it is deleted by the revisit unless it is `r₀`. A reader not yet added is not in
`H` and is added after the revisit. -/
theorem reader_mem_A (hx : CtxN M P next J c₀ Gt r₀ p₀) (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X)
    {q : Ev Q} (hq : Gt.mrf q = some (.w p₀)) (hqc : q ∈ c.G.events) : q ∈ A := by
  rcases hI.mem_X.mp (hI.pfx.events_subset hqc) with h | h
  · exact absurd h (case2_readers_outX hx.dom.pfx hx.nmem hq).2
  · exact h

theorem reader_mem_del (hx : CtxN M P next J c₀ Gt r₀ p₀) (hI : LoopInvN M tie P J c₀ Gt r₀ p₀ c A X)
    (hporf : ∀ x, (c.add p₀ none none none).G.porf x p₀ → x ∈ (prefixExt c₀.G Gt p₀).events)
    (hporf' : ∀ x ∈ c.G.events, x ∉ c₀.order → x ∉ A → (c.add p₀ none none none).G.porf x p₀)
    {q : Ev Q} (hq : Gt.mrf q = some (.w p₀)) (hqc : q ∈ c.G.events) (hqr : q ≠ r₀) :
    q ∈ (c.add p₀ none none none).del r₀ p₀ :=
  ((hI.delHyp hx hporf hporf').del_iff hI.inv).mpr ⟨hI.reader_mem_A hx hq hqc, hqr⟩

end LoopInvN

/-! ### Case 1 of `GetNext` (proved) -/

/-- **`case1_existsX`** (Must's `case1_exists`): if the message and memory sources in `G_t` of
`e = next(G_s)` are in `G_s` (or are `⊥`/`init`), `GetNext` takes Case 1 and its result meets
`CallSpec`. -/
theorem case1_existsX (hS : SchedSel M P pend next) {c : Config Q} {Gt : Graph Q} {e : Ev Q}
    (hd : CallDomN M P next J c Gt e)
    (hsrc : ∀ s, Gt.rf e = some (.snd s) → s ∈ c.G.events)
    (hmsrc : ∀ w, Gt.mrf e = some (.w w) → w ∈ c.G.events) :
    ∃ S c', GetNextN M tie P next (.call c Gt) S c' ∧ CallSpecN M tie P next c Gt e S c' ∧
      S = [c'] ∧ StepNRN M next c c' ∧ Pfx M P c'.G Gt := by
  obtain ⟨c', hs, hord, hG, hp'⟩ := next_prefix_case1X hS hd.pfx hd.next hd.mem hsrc hmsrc
  have he' : e ∈ c'.G.events := by
    rw [hG, restrict_events]
    exact Finset.mem_inter.mpr ⟨hd.mem, Finset.mem_insert_self _ _⟩
  have hsub : c.G.events ⊆ c'.G.events := by
    rw [hG, restrict_events]
    exact fun x hx => Finset.mem_inter.mpr ⟨hd.pfx.events_subset hx, Finset.mem_insert_of_mem hx⟩
  have hpc : Pfx M P c.G c'.G := Pfx.of_between hd.pfx hp' hsub
  have heG : e ∉ c.G.events := hd.inv.wf.not_mem_of_idx_eq_cnt (hS.nextEv_of_next hd.next).2
  refine ⟨[c'], c', .case1 hs hp', ⟨.single hs.stepN, hp', ⟨hpc, fun h => heG (h ▸ he')⟩, he',
    hord ▸ List.prefix_refl _, fun d hd' => ?_⟩, rfl, hs, hp'⟩
  rw [List.mem_singleton] at hd'
  subst hd'
  exact ⟨hord ▸ List.prefix_refl _, hpc.pre⟩

/-! ### Availability is stable (Must's `availM_stable`, Lemma A.15), under Q7 -/

/-- A send matches receives of one thread only. -/
theorem Ev.Matches.tid_eq {s r r' : Ev Q} (h : s.Matches r) (h' : s.Matches r') :
    r.tid = r'.tid := by
  unfold Ev.Matches at h h'
  split at h
  · next ls lr h1 h2 =>
    split at h'
    · next ls' lr' h1' h2' =>
      rw [h1] at h1'
      cases h1'
      have a := Must.Ev.Matches.dst? h
      have b := Must.Ev.Matches.dst? h'
      simp only at a b
      rw [a] at b
      exact Option.some.inj b
    · exact h'.elim
  · exact h.elim

/-- The source of a consistent blocking-receive extension is an unread matching send. -/
theorem us_of_cons_add {G : Graph Q} {e s : Ev Q} (hG : G.Wf) (he : e ∉ G.events)
    (hc : M.cons (G.add e (some (.snd s)) none none)) : s ∈ G.US ∧ s.Matches e := by
  have hw := M.wf _ hc
  have h1 : (G.add e (some (.snd s)) none none).rf e = some (.snd s) := by simp
  have hm := hw.rf_match _ _ h1
  have hsm := hw.rf_mem _ _ h1
  have hse : s ≠ e := fun h => hm.isSend.not_isRecv (h ▸ hm.isRecv)
  refine ⟨G.mem_US.mpr ⟨(Finset.mem_insert.mp hsm).resolve_left hse, hm.isSend, fun q hq hrf => ?_⟩, hm⟩
  have hqe : q ≠ e := fun h => he (h ▸ hq)
  have h2 : (G.add e (some (.snd s)) none none).rf q = some (.snd s) := by
    simp only [add_rf]
    rw [Function.update_of_ne hqe]
    exact hrf
  exact hqe (hw.rf_once _ _ _ h2 h1)

/-- Q7 (Must's `exists_src_iff`), derived from `ext_recvB`: for a consistent `G` and a fresh
blocking receive, a consistent source exists iff an unread matching send exists. -/
theorem exists_src_iff {G : Graph Q} {e : Ev Q} (hG : M.cons G) (hidx : e.idx = G.cnt e.tid)
    (hB : e.IsRecvB) :
    (∃ s ∈ G.S, M.cons (G.add e (some (.snd s)) none none)) ↔ ∃ s ∈ G.US, s.Matches e := by
  constructor
  · rintro ⟨s, -, hs⟩
    exact ⟨s, us_of_cons_add (M.wf _ hG) ((M.wf _ hG).not_mem_of_idx_eq_cnt hidx) hs⟩
  · rintro ⟨s, hU, hm⟩
    rcases M.ext_recvB G e hG hidx hB with h | h
    · exact h
    · obtain ⟨hs1, hs2, hs3⟩ := G.mem_US.mp hU
      obtain ⟨r, hr, hrs⟩ := h s ((Graph.mem_S _).mpr ⟨hs1, hs2⟩) hm
      exact absurd hrs (hs3 r hr)

/-- Must's `thread_eq_of_not_mem`: if the next event `e` of thread `t` in `G ⊑ G'` is not in
`G'`, then thread `t` has no event of `G'` outside `G`. -/
theorem thread_eq_of_not_mem {G G' : Graph Q} (hG : G.Wf) (hG' : G'.Wf) (hE' : P.Exec G')
    (hp : G.IsPrefixOf G') {t : Tid} {e : Ev Q} (hn : P.nextEv G t = some e)
    (heG' : e ∉ G'.events) {x : Ev Q} (hx : x ∈ G'.events) (hxt : x.tid = t) : x ∈ G.events := by
  have hsub := hp.events_subset
  by_contra hxG
  have hge : G.cnt t ≤ x.idx := by
    by_contra hlt
    obtain ⟨y, hy, hyt, hyi⟩ := (hG.exists_idx_iff t x.idx).mpr (not_le.mp hlt)
    exact hxG (hG'.idx_inj y (hsub hy) x hx (hyt.trans hxt.symm) hyi ▸ hy)
  obtain ⟨x0, hx0, hx0t, hx0i⟩ : ∃ x0 ∈ G'.events, x0.tid = t ∧ x0.idx = G.cnt t := by
    rcases Nat.lt_or_eq_of_le hge with h | h
    · obtain ⟨x0, h1, h2, h3⟩ := hG'.idx_contig x hx _ h
      exact ⟨x0, h1, h2.trans hxt, h3⟩
    · exact ⟨x, hx, hxt, h.symm⟩
  have htr : G'.traceBefore P.init t (G.cnt t) = G.trace P.init t := by
    unfold trace
    refine traceBefore_congr fun j hj => (retAt_congr (fun y h1 h2 => ?_)
      (fun y hy _ _ => ?_)).symm
    · refine ⟨fun h => hsub h, fun h => ?_⟩
      obtain ⟨y', hy', h1', h2'⟩ := (hG.exists_idx_iff t y.idx).mpr (h2 ▸ hj)
      rwa [← hG'.idx_inj y' (hsub hy') y h (h1'.trans h1.symm) h2']
    · exact ⟨hp.rf_eq hy, hp.mrf_eq hy, hp.nd_eq hy⟩
  have hl := hE' x0 hx0
  rw [hx0t, hx0i, htr] at hl
  unfold Program.nextEv at hn
  rw [hl] at hn
  simp only [Option.map_some, Option.some.injEq] at hn
  apply heG'
  rw [← hn]
  convert hx0 using 1
  cases x0
  simp_all

/-- Lemma A.15 (Must's `availM_stable`), mixed, through `exists_src_iff`: an event available in `G ⊑ G'`
and not in `G'` is available in `G'`. -/
theorem availM_stable {G G' : Graph Q} (hp : Pfx M P G G') {e : Ev Q}
    (he : e ∈ M.availM P G) (heG' : e ∉ G'.events) : e ∈ M.availM P G' := by
  have hGw := hp.wf
  have hG'w := hp.wf'
  have hsub := hp.events_subset
  obtain ⟨t, ht, hn, hu⟩ := M.mem_availM_iff'.mp he
  have het : e.tid = t := nextEv_tid hn
  have hthr := fun {x : Ev Q} (hx : x ∈ G'.events) (hxt : x.tid = t) =>
    thread_eq_of_not_mem hGw hG'w hp.exec' hp.pre hn heG' hx hxt
  have hcnt : G'.cnt t = G.cnt t := by
    unfold Graph.cnt
    congr 1
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨hthr h1 h2, h2⟩, fun ⟨h1, h2⟩ => ⟨hsub h1, h2⟩⟩
  have htr : G'.trace P.init t = G.trace P.init t := by
    unfold trace
    rw [hcnt]
    refine traceBefore_congr fun j hj => (retAt_congr (fun y h1 h2 => ?_)
      (fun y hy _ _ => ?_)).symm
    · exact ⟨fun h => hsub h, fun h => hthr h h1⟩
    · exact ⟨hp.rf_eq hy, hp.mrf_eq hy, hp.nd_eq hy⟩
  have hn' : P.nextEv G' t = some e := by
    unfold Program.nextEv at hn ⊢
    rw [htr, hcnt]
    exact hn
  refine M.mem_availM_iff'.mpr ⟨t, ht, hn', ?_⟩
  rcases hu with hu | ⟨s, -, hc⟩
  · exact Or.inl hu
  · by_cases hB : e.IsRecvB
    · right
      have heG : e ∉ G.events := fun h => heG' (hsub h)
      obtain ⟨hs, hm⟩ := us_of_cons_add hGw heG hc
      obtain ⟨hs1, hs2, hs3⟩ := G.mem_US.mp hs
      have hsG' : s ∈ G'.US := by
        refine G'.mem_US.mpr ⟨hsub hs1, hs2, fun q hq hrf => ?_⟩
        have hmq := hG'w.rf_match _ _ hrf
        have hqt : q.tid = t := (hmq.tid_eq hm).trans het
        have hqG := hthr hq hqt
        exact hs3 q hqG (by rw [hp.rf_eq hqG]; exact hrf)
      exact (exists_src_iff hp.cons' (P.idx_of_nextEv hn') hB).mpr ⟨s, hsG', hm⟩
    · exact Or.inl hB

/-- An available event of a prefix of a full graph is in the full graph. -/
theorem mem_of_nextP_of_full {M : Model Q} {G Gf : Graph Q} (hp : Pfx M P G Gf)
    (hf : M.FullM P Gf) {e : Ev Q} (hn : M.nextP P G = some e) : e ∈ Gf.events := by
  by_contra he
  have := availM_stable hp (Model.mem_availM_of_nextP hn) he
  rw [show M.toModelX.availM P Gf = [] from hf] at this
  exact List.not_mem_nil this

/-- The scheduler `nextP` of a model satisfies the selection contract. -/
theorem Model.schedSel (M : Model Q) (P : Program Q) :
    SchedSel M.toModelX P (fun _ _ => False) (M.nextP P) :=
  schedSel_nextP M.toModelX P

/-- A graph with a usable event has a chosen event (`nextP_isSome_of_mem`). -/
theorem SchedSel.isSome_of_mem (hS : SchedSel M P pend next) {G : Graph Q} {y : Ev Q}
    (h : y ∈ M.availM P G) : ∃ e, next G = some e := by
  cases hn : next G with
  | some e => exact ⟨e, rfl⟩
  | none =>
    have hf : M.FullM P G := (hS.none_iff G).mp hn
    unfold ModelX.FullM at hf
    rw [hf] at h
    exact absurd h (List.not_mem_nil)

/-- The chosen event of a prefix of a full graph is in the full graph (`mem_of_nextP_of_full`). -/
theorem SchedSel.next_mem_of_full (hS : SchedSel M P pend next) {G Gf : Graph Q}
    (hp : Pfx M P G Gf) (hf : M.FullM P Gf) {e : Ev Q} (hn : next G = some e) : e ∈ Gf.events := by
  by_contra he
  have := availM_stable hp (hS.avail G e hn) he
  rw [show M.availM P Gf = [] from hf] at this
  exact List.not_mem_nil this

end Mixed.Pf

#print axioms Mixed.Pf.Pfx.avail_of_next
#print axioms Mixed.Pf.exists_avail_of_sPfx
#print axioms Mixed.Pf.LoopInvN.delHyp
#print axioms Mixed.Pf.LoopInvN.mem_base_eq
#print axioms Mixed.Pf.LoopInvN.delList_eq
#print axioms Mixed.Pf.LoopInvN.reader_mem_A
#print axioms Mixed.Pf.LoopInvN.reader_mem_del
#print axioms Mixed.Pf.exists_src_iff
#print axioms Mixed.Pf.availM_stable
#print axioms Mixed.Pf.case1_existsX
