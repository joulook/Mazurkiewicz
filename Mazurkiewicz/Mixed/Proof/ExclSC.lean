import Mazurkiewicz.Mixed.Proof.ExclPend
import Mazurkiewicz.Condpor.Rmw.SC

/-!
# The SC instance with atomicity

* `scX P`: SC with asynchronous messages and atomicity (`consSCX`) as a `ModelX`. The clauses
  other than atomicity are those of `Model.sc`; atomicity survives a restriction to a closed set
  (`atomic_restrict`) and the addition of an event that completes no pair (`atomic_add`).
* `scX_extensible`: the write clauses. A non-exclusive write completes no pair; the write of a
  prospective pair whose read reads the `co`-last write is the immediate successor of that write
  when it is placed `co`-last.
* `scX_exclExtensible`: the write of a prospective pair, placed directly after the source `s` of
  its read, keeps `hb` acyclic (`Maz.Acyclic.of_insert`: every edge out of the write leads to a
  write `co`-after `s`, which each event with an edge into the write reaches in the graph), and
  keeps atomicity when no completed pair reads `s`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-! ### Immediate `co` successors under a change of `co` -/

section ImmCo

variable {G G' : Graph Q} {x : Loc} {s : MSrc Q} {m e : Ev Q}

theorem Graph.ImmCo.of_co_eq (h : G.ImmCo x s m) (hco : G'.co x = G.co x) : G'.ImmCo x s m := by
  cases s with
  | init => obtain ⟨l, hl⟩ := h; exact ⟨l, hco.trans hl⟩
  | w p => obtain ⟨l₁, l₂, hl⟩ := h; exact ⟨l₁, l₂, hco.trans hl⟩

theorem Graph.ImmCo.of_co_append (h : G.ImmCo x s m) (hco : G'.co x = G.co x ++ [e]) :
    G'.ImmCo x s m := by
  cases s with
  | init => obtain ⟨l, hl⟩ := h; exact ⟨l ++ [e], by rw [hco, hl]; rfl⟩
  | w p => obtain ⟨l₁, l₂, hl⟩ := h; exact ⟨l₁, l₂ ++ [e], by rw [hco, hl]; simp⟩

/-- An insertion directly after `s` keeps the immediate successors of the other writes
(`Condpor.Graph.ImmCo.addWrite_of_ne`). -/
theorem Graph.ImmCo.of_co_placeAfter {s' : MSrc Q} (h : G.ImmCo x s' m) (hne : s' ≠ s)
    (hco : G'.co x = placeAfter (G.co x) e s) : G'.ImmCo x s' m := by
  cases s with
  | init =>
    cases s' with
    | init => exact absurd rfl hne
    | w p' => obtain ⟨l₁, l₂, hl⟩ := h; exact ⟨e :: l₁, l₂, by rw [hco, hl]; rfl⟩
  | w p =>
    cases s' with
    | init =>
      obtain ⟨l, hl⟩ := h
      obtain ⟨l', hl'⟩ := List.exists_insertAfter_cons m l p e
      exact ⟨l', by rw [hco, hl]; exact hl'⟩
    | w p' =>
      obtain ⟨l₁, l₂, hl⟩ := h
      have hpp : p' ≠ p := fun h' => hne (by rw [h'])
      obtain ⟨m₁, m₂, hm⟩ := List.exists_insertAfter_adj (l₁ := l₁) (l₂ := l₂) (w := m) (x := e) hpp
      exact ⟨m₁, m₂, by rw [hco, hl]; exact hm⟩

/-- The placed write is the immediate successor of its place. -/
theorem Graph.ImmCo.placeAfter_self (hv : ∀ p, s = .w p → p ∈ G.co x)
    (hco : G'.co x = placeAfter (G.co x) e s) : G'.ImmCo x s e := by
  cases s with
  | init => exact ⟨G.co x, hco⟩
  | w p =>
    obtain ⟨l₁, l₂, h⟩ := List.exists_insertAfter_split (x := e) (hv p rfl)
    exact ⟨l₁, l₂, hco.trans h⟩

end ImmCo

/-! ### Pairs under an addition and a restriction -/

/-- A completed pair of an add-like successor whose write is old is one of `c`. -/
theorem Config.AddLike.rmw_old (P : XProg Q) {c c' : Config Q} {e : Ev Q} (hA : AddLike c c' e)
    (hw : c.G.Wf) {q m : Ev Q} (h : P.RMW c'.G q m) (hme : m ≠ e) : P.RMW c.G q m := by
  obtain ⟨hq, hm, ht, hi, hR, hW, hXq, hXm⟩ := h
  have hmc : m ∈ c.G.events := by
    rw [hA.events, Finset.mem_insert] at hm; exact hm.resolve_left hme
  have hqe : q ≠ e := by
    intro hqe
    rw [hqe] at ht hi
    have h1 := hw.idx_lt_cnt hmc
    rw [ht, ← hA.idx] at h1
    omega
  have hqc : q ∈ c.G.events := by
    rw [hA.events, Finset.mem_insert] at hq; exact hq.resolve_left hqe
  exact ⟨hqc, hmc, ht, hi, hR, hW, (hA.isEx_iff P hw hqc).mp hXq, (hA.isEx_iff P hw hmc).mp hXm⟩

theorem addLike_graph_add {G : Graph Q} (hG : G.Wf) {e : Ev Q} (hidx : e.idx = G.cnt e.tid)
    (src : Option (Src Q)) (msrc : Option (MSrc Q)) (out : Option Val) :
    AddLike (⟨G, []⟩ : Config Q) ((⟨G, []⟩ : Config Q).add e src msrc out) e :=
  ⟨hG.not_mem_of_idx_eq_cnt hidx, hidx, rfl, rfl, fun y hy => by
    simp only [Config.add, add_rf, add_mrf, add_nd, Function.update_of_ne hy, and_self]⟩

theorem addLike_graph_addAt {G : Graph Q} (hG : G.Wf) {e : Ev Q} (hidx : e.idx = G.cnt e.tid)
    (wp : MSrc Q) : AddLike (⟨G, []⟩ : Config Q) ((⟨G, []⟩ : Config Q).addAt e wp) e :=
  ⟨hG.not_mem_of_idx_eq_cnt hidx, hidx, rfl, rfl, fun y hy => by
    simp only [Config.addAt, Graph.addAt, Function.update_of_ne hy, and_self]⟩

/-- Atomicity survives an addition (`co`-last for a write) when every pair it completes has the
added write as the immediate successor of its read's source. -/
theorem atomic_add_of_new {P : XProg Q} {G : Graph Q} (hG : G.Wf) (hat : P.Atomic G) {e : Ev Q}
    (hidx : e.idx = G.cnt e.tid) {src : Option (Src Q)} {msrc : Option (MSrc Q)}
    {out : Option Val}
    (hnew : ∀ q s y, P.RMW (G.add e src msrc out) q e → (G.add e src msrc out).mrf q = some s →
      e.IsWriteOf y → (G.add e src msrc out).ImmCo y s e) :
    P.Atomic (G.add e src msrc out) := by
  have hA := addLike_graph_add hG hidx src msrc out
  intro q m hqm s hs y hy
  by_cases hme : m = e
  · rw [hme] at hqm hy ⊢
    exact hnew q s y hqm hs hy
  · have hold : P.RMW G q m := hA.rmw_old P hG hqm hme
    have hqe : q ≠ e := fun h => hA.nmem (h ▸ hold.1)
    have hs' : G.mrf q = some s := ((hA.src q hqe).2.1).symm.trans hs
    have hI := hat q m hold s hs' y hy
    rcases co_add_cases (G := G) (e := e) (src := src) (msrc := msrc) (out := out) y with h | ⟨-, h⟩
    · exact hI.of_co_eq h
    · exact hI.of_co_append h

/-- Atomicity survives the addition of an event that completes no pair. -/
theorem atomic_add {P : XProg Q} {G : Graph Q} (hG : G.Wf) (hat : P.Atomic G) {e : Ev Q}
    (hidx : e.idx = G.cnt e.tid) {src : Option (Src Q)} {msrc : Option (MSrc Q)}
    {out : Option Val} (hnew : ∀ q, ¬ P.RMW (G.add e src msrc out) q e) :
    P.Atomic (G.add e src msrc out) :=
  atomic_add_of_new hG hat hidx fun q _ _ h => absurd h (hnew q)

/-- Atomicity survives a restriction to a closed set. -/
theorem atomic_restrict {P : XProg Q} {G : Graph Q} (hat : P.Atomic G) {E : Finset (Ev Q)}
    (hE : G.Closed E) : P.Atomic (G.restrict E) := by
  have hcl : ∀ {a b : Ev Q}, G.porfStep a b → b ∈ G.events → b ∈ E → a ∈ E := fun h hb hbE =>
    (Finset.mem_inter.mp (Finset.mem_coe.mp
      (hE h (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hb, hbE⟩))))).2
  have hex : ∀ z ∈ (G.restrict E).events, P.IsEx (G.restrict E) z ↔ P.IsEx G z := fun z hz => by
    obtain ⟨hzG, hzE⟩ := Finset.mem_inter.mp hz
    refine P.isEx_congr (traceBefore_congr_thread fun y hyt hyi => ⟨?_, fun hy => ?_⟩)
    · refine ⟨fun h => (Finset.mem_inter.mp h).1, fun hy => Finset.mem_inter.mpr ⟨hy, ?_⟩⟩
      exact hcl (Or.inl ⟨hy, hzG, hyt, hyi⟩) hzG hzE
    · have hyE := (Finset.mem_inter.mp hy).2
      simp only [restrict_rf, restrict_mrf, restrict_nd, hyE, ↓reduceIte, and_self]
  intro q m hqm s hs y hy
  obtain ⟨hq, hm, ht, hi, hR, hW, hXq, hXm⟩ := hqm
  obtain ⟨hqG, hqE⟩ := Finset.mem_inter.mp hq
  obtain ⟨hmG, hmE⟩ := Finset.mem_inter.mp hm
  have hs' : G.mrf q = some s := by
    simpa only [restrict_mrf, hqE, ↓reduceIte] using hs
  have hI := hat q m ⟨hqG, hmG, ht, hi, hR, hW, (hex q hq).mp hXq, (hex m hm).mp hXm⟩ s hs' y hy
  cases s with
  | init =>
    obtain ⟨l, hl⟩ := hI
    exact ⟨l.filter (fun z => decide (z ∈ E)), by simp [restrict_co, hl, hmE]⟩
  | w p =>
    obtain ⟨l₁, l₂, hl⟩ := hI
    have hpE : p ∈ E := hcl (Or.inr (Or.inr ⟨hqG, hs'⟩)) hqG hqE
    exact ⟨l₁.filter (fun z => decide (z ∈ E)), l₂.filter (fun z => decide (z ∈ E)), by
      simp [restrict_co, hl, List.filter_append, hpE, hmE]⟩

/-! ### The model -/

/-- SC with asynchronous messages and atomicity, as a `ModelX`. -/
noncomputable def scX (P : XProg Q) : ModelX Q where
  cons := consSCX P
  wf := fun _ h => h.1.1
  empty := ⟨(Model.sc : Model Q).empty, fun _ _ h => absurd h.1 (by simp [Graph.empty])⟩
  prefixClosed := fun G E hG hE =>
    ⟨(Model.sc : Model Q).prefixClosed G E hG.1 hE, atomic_restrict hG.2 hE⟩
  ext_send := fun G e hG hidx hS => ⟨(Model.sc : Model Q).ext_send G e hG.1 hidx hS,
    atomic_add hG.1.1 hG.2 hidx fun _ h => h.2.2.2.2.2.1.not_isSend hS⟩
  ext_loc := fun G e hG hidx hL => ⟨(Model.sc : Model Q).ext_loc G e hG.1 hidx hL,
    atomic_add hG.1.1 hG.2 hidx fun _ h => h.2.2.2.2.2.1.not_isLoc hL⟩
  ext_nd := fun G e v hG hidx hN hv => ⟨(Model.sc : Model Q).ext_nd G e v hG.1 hidx hN hv,
    atomic_add hG.1.1 hG.2 hidx fun _ h => h.2.2.2.2.2.1.not_isND hN⟩
  ext_bot := fun G e hG hidx hNB => ⟨(Model.sc : Model Q).ext_bot G e hG.1 hidx hNB,
    atomic_add hG.1.1 hG.2 hidx fun _ h => h.2.2.2.2.2.1.not_isRecv hNB.isRecv⟩
  ext_recvB := fun G e hG hidx hB => by
    rcases (Model.sc : Model Q).ext_recvB G e hG.1 hidx hB with ⟨s, hs, hc⟩ | h
    · exact Or.inl ⟨s, hs, hc, atomic_add hG.1.1 hG.2 hidx fun _ h =>
        h.2.2.2.2.2.1.not_isRecv hB.isRecv⟩
    · exact Or.inr h
  ext_read := fun G e x hG hidx hR => ⟨(Model.sc : Model Q).ext_read G e x hG.1 hidx hR,
    atomic_add hG.1.1 hG.2 hidx fun _ h => h.2.2.2.2.2.1.not_isRead hR.isRead⟩

/-! ### The write clauses -/

/-- The read of a prospective pair reads the location of the write
(`Condpor.XProgram.Mate.read_act`). -/
theorem XProg.Mate.readOf {P : XProg Q} {G : Graph Q} (hE : P.Exec G) {r e : Ev Q} {x : Loc}
    (hm : P.Mate G r e) (hx : e.IsWriteOf x) : r.IsReadOf x := by
  have h2 := hm.2.2.2.2.2.1
  obtain ⟨hr, -, -, -, hn, -, -, hex⟩ := hm
  obtain ⟨v, hv⟩ := hx
  have hcnt : G.cnt r.tid = r.idx + 1 := by
    have h1 := P.idx_of_nextEv hn
    rw [nextEv_tid hn] at h1
    omega
  unfold Program.nextEv at hn
  obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hn
  dsimp only at hv hex
  rw [hv] at hl
  obtain ⟨u₀, a, hu, -, hs0⟩ := P.ex_write r.tid _ x v hex hl
  have htr : G.trace P.init r.tid =
      G.traceBefore P.init r.tid r.idx ++ [G.retAt P.init r.tid r.idx] := by
    unfold Graph.trace Graph.traceBefore
    rw [hcnt, List.range_succ, List.map_append, List.map_singleton]
  rw [htr] at hu
  obtain ⟨h1, -⟩ := List.append_inj' hu rfl
  have := hE r hr
  rw [h1, hs0] at this
  exact (Option.some.inj this).symm

/-- `scX` satisfies the write clauses (`Condpor.SC.extensibleX`). -/
theorem scX_extensible (P : XProg Q) : ExtensibleE P (scX P) where
  ext_write := fun G e x hG _ hc hn hx hex => by
    have hidx := P.idx_of_nextEv hn
    refine ⟨(Model.sc : Model Q).ext_write G e x hc.1 hidx hx, atomic_add hG hc.2 hidx fun q h => ?_⟩
    have hA := addLike_graph_add hG hidx none none none
    have htr : G.traceBefore P.init e.tid e.idx =
        (G.add e none none none).traceBefore P.init e.tid e.idx :=
      hA.traceBefore_eq hG (Or.inr le_rfl)
    have h1 : P.ex e.tid ((G.add e none none none).traceBefore P.init e.tid e.idx) = true :=
      h.2.2.2.2.2.2.2
    rw [← htr, hidx] at h1
    unfold Graph.trace at hex
    rw [hex] at h1
    exact Bool.false_ne_true h1
  ext_wex := fun G r e x hG _ hc hm hx hmax => by
    have hidx := P.idx_of_nextEv hm.2.2.2.2.1
    refine ⟨(Model.sc : Model Q).ext_write G e x hc.1 hidx hx,
      atomic_add_of_new hG hc.2 hidx fun q s y hqe hs hy => ?_⟩
    have hA := addLike_graph_add hG hidx none none none
    have hq : q ∈ G.events := by
      have := hqe.1
      rw [add_events, Finset.mem_insert] at this
      exact this.resolve_left fun h => hqe.2.2.2.2.1.not_isWrite (h ▸ hx.isWrite)
    have hqr : q = r := hG.idx_inj q hq r hm.1
      (hqe.2.2.1.symm.trans (nextEv_tid hm.2.2.2.2.1)) (by
        have h1 := hqe.2.2.2.1
        have h2 := hm.2.2.2.2.2.1
        omega)
    have hqne : q ≠ e := fun h => hA.nmem (h ▸ hq)
    have hs' : G.mrf q = some s := ((hA.src q hqne).2.1).symm.trans hs
    rw [hqr, hmax] at hs'
    cases hs'
    rw [← hx.loc_eq hy]
    have hco : (G.add e none none none).co x = G.co x ++ [e] := by rw [add_co, if_pos hx]
    rcases hl : (G.co x).getLast? with _ | p
    · rw [maxWrite_eq_init.mpr (List.getLast?_eq_none_iff.mp hl)]
      exact ⟨[], by rw [hco, List.getLast?_eq_none_iff.mp hl]; rfl⟩
    · rw [maxWrite_eq_w.mpr hl]
      obtain ⟨l', hl'⟩ := List.getLast?_eq_some_iff.mp hl
      exact ⟨l', [], by rw [hco, hl']; simp⟩

/-- Well-formedness of a placement at any position follows from the `co`-last placement. -/
theorem Graph.Wf.addAt_of_add {G : Graph Q} (hG : G.Wf) {e : Ev Q} (he : e ∉ G.events)
    (wp : MSrc Q) (h : (G.add e none none none).Wf) : (G.addAt e wp).Wf := by
  refine ⟨h.idx_inj, h.idx_contig, h.rf_isSome, h.rf_bot, h.rf_mem, h.rf_once, h.rf_match,
    h.mrf_isSome, h.mrf_mem, h.nd_isSome, h.nd_mem, fun y z => ?_, fun y => ?_, h.porf_irrefl⟩
  · have h1 : z ∈ (G.add e none none none).co y ↔
        z ∈ (G.add e none none none).events ∧ z.IsWriteOf y := h.co_mem y z
    refine Iff.trans ?_ h1
    change z ∈ (if e.IsWriteOf y then placeAfter (G.co y) e wp else G.co y) ↔
      z ∈ (if e.IsWriteOf y then G.co y ++ [e] else G.co y)
    split_ifs
    · cases wp <;> simp [placeAfter, or_comm]
    · exact Iff.rfl
  · change (if e.IsWriteOf y then placeAfter (G.co y) e wp else G.co y).Nodup
    split_ifs
    · cases wp with
      | init => exact List.nodup_cons.mpr ⟨fun h' => he (hG.co_sub h'), hG.co_nodup y⟩
      | w p => exact (hG.co_nodup y).insertAfter (fun h' => he (hG.co_sub h'))
    · exact hG.co_nodup y

/-- `scX` satisfies exclusive-write extensibility (`Condpor.SC.exclExtensible`): the write is
placed directly after the source of its read. -/
theorem scX_exclExtensible (P : XProg Q) : ExclExtensibleE P (scX P) := by
  intro G r e x s hG hE hc hm hx hrs hfree
  have hn := hm.2.2.2.2.1
  have hidx := P.idx_of_nextEv hn
  have he : e ∉ G.events := hG.not_mem_of_idx_eq_cnt hidx
  have hr : r ∈ G.events := hm.1
  have hrx : r.IsReadOf x := hm.readOf hE hx
  have hret : e.tid = r.tid := nextEv_tid hn
  have hrei : e.idx = r.idx + 1 := hm.2.2.2.2.2.1
  have hcoe : ∀ y, e ∉ G.co y := fun y h => he (hG.co_sub h)
  have hv : ValidPos G x s := by
    cases s with
    | init => trivial
    | w p =>
      obtain ⟨hp, y, hry, hpy⟩ := hG.mrf_mem _ _ hrs
      rw [hrx.loc_eq hry]
      exact (hG.co_mem y p).mpr ⟨hp, hpy⟩
  have hpx : ∀ p, s = .w p → p ∈ G.co x := fun p h => by rw [h] at hv; exact hv
  have hco' : ∀ y, (G.addAt e s).co y = if e.IsWriteOf y then placeAfter (G.co y) e s else G.co y :=
    fun _ => rfl
  have hcox : (G.addAt e s).co x = placeAfter (G.co x) e s := by rw [hco', if_pos hx]
  have hcoy : ∀ y, e ∈ (G.addAt e s).co y → y = x := fun y h => by
    rw [hco'] at h
    split_ifs at h with hy
    · exact (hx.loc_eq hy).symm
    · exact absurd h (hcoe y)
  have hbef : ∀ y a b, a ≠ e → b ≠ e → (((G.addAt e s).co y).Before a b ↔ (G.co y).Before a b) := by
    intro y a b ha hb
    rw [hco']
    split_ifs
    · cases s with
      | init =>
        change (e :: G.co y).Before a b ↔ _
        rw [List.before_cons_iff]
        simp [Ne.symm ha, Ne.symm hb]
      | w p => exact List.before_insertAfter_old ha hb
    · exact Iff.rfl
  have hmemco : ∀ y z, z ≠ e → (z ∈ (G.addAt e s).co y ↔ z ∈ G.co y) := fun y z hz => by
    rw [hco']
    split_ifs
    · cases s <;> simp [placeAfter, hz]
    · exact Iff.rfl
  have hev : ∀ z, z ≠ e → (z ∈ (G.addAt e s).events ↔ z ∈ G.events) := fun z hz => by
    change z ∈ insert e G.events ↔ _
    simp [hz]
  have hrf : ∀ z, z ≠ e → (G.addAt e s).rf z = G.rf z := fun z hz => by
    change Function.update G.rf e none z = _
    rw [Function.update_of_ne hz]
  have hmrf : ∀ z, z ≠ e → (G.addAt e s).mrf z = G.mrf z := fun z hz => by
    change Function.update G.mrf e none z = _
    rw [Function.update_of_ne hz]
  have hrfe : (G.addAt e s).rf e = none := by change Function.update G.rf e none e = _; simp
  have hmrfe : (G.addAt e s).mrf e = none := by change Function.update G.mrf e none e = _; simp
  have hwadd : (G.add e none none none).Wf := ((Model.sc : Model Q).ext_write G e x hc.1 hidx hx).1
  -- the edges out of the write lead to writes `co`-after `s`
  have hout : ∀ b, (G.addAt e s).hbStep e b → b ∈ G.co x ∧
      (s = .init ∨ ∃ p, s = .w p ∧ (G.co x).Before p b) := by
    intro b h
    rcases h with h | ⟨y, h⟩ | ⟨y, -, hey, -⟩
    · exact absurd (show (G.add e none none none).porfStep e b from h)
        (hG.not_porfStep_add_left hidx (fun _ h => by cases h) (fun _ h => by cases h) b)
    · have hy := hcoy y h.1
      rw [hy, hcox] at h
      cases s with
      | init =>
        have h' : (e :: G.co x).Before e b := h
        rw [List.before_cons_iff] at h'
        rcases h' with ⟨-, -, hb⟩ | ⟨h1, -⟩
        · exact ⟨hb, Or.inl rfl⟩
        · exact absurd rfl h1
      | w p =>
        have h' := (List.before_insertAfter_new_left (hpx p rfl) (hcoe x)).mp h
        exact ⟨h'.2.1, Or.inr ⟨p, rfl, h'⟩⟩
    · exact absurd hx.isWrite hey.not_isWrite
  -- each event with an edge into the write reaches every such write in `G`
  have hin : ∀ a b, a ≠ e → (G.addAt e s).hbStep a e → b ∈ G.co x →
      (s = .init ∨ ∃ p, s = .w p ∧ (G.co x).Before p b) → TransGen G.hbStep a b := by
    intro a b hae h hb hbs
    have hfr : G.frRel r b := by
      refine ⟨x, hr, hrx, hb, ?_⟩
      rcases hbs with rfl | ⟨p, rfl, hpb⟩
      · exact Or.inl hrs
      · exact Or.inr ⟨p, hrs, hpb⟩
    rcases h with (hpo | ⟨-, h⟩ | ⟨-, h⟩) | ⟨y, h⟩ | ⟨y, ha, hay, hey, hsrc⟩
    · obtain ⟨ha, -, ht, hi⟩ := hpo
      have haG := (hev a hae).mp ha
      by_cases har : a = r
      · rw [har]; exact TransGen.single (Or.inr (Or.inr hfr))
      · have hlt : a.idx < r.idx := by
          rcases Nat.lt_or_ge a.idx r.idx with h | h
          · exact h
          · exact absurd (hG.idx_inj a haG r hr (ht.trans hret) (by omega)) har
        exact TransGen.head (Or.inl (Or.inl ⟨haG, hr, ht.trans hret, hlt⟩))
          (TransGen.single (Or.inr (Or.inr hfr)))
    · rw [hrfe] at h; cases h
    · rw [hmrfe] at h; cases h
    · have hy := hcoy y h.2.1
      rw [hy, hcox] at h
      cases s with
      | init =>
        have h' : (e :: G.co x).Before a e := h
        rw [List.before_cons_iff] at h'
        rcases h' with ⟨h1, -⟩ | ⟨-, h2, -⟩
        · exact absurd h1.symm hae
        · exact absurd rfl h2
      | w p =>
        rcases hbs with h0 | ⟨p', hp', hpb⟩
        · cases h0
        · rw [← MSrc.w.inj hp'] at hpb
          rcases (List.before_insertAfter_new_right (hpx p rfl) (hcoe x)).mp h with rfl | hap
          · exact TransGen.single (Or.inr (Or.inl ⟨x, hpb⟩))
          · exact TransGen.single (Or.inr (Or.inl ⟨x, hap.trans hpb⟩))
    · have hy := hcoy y hey
      rw [hy] at hay hsrc
      have haG := (hev a hae).mp ha
      rw [hmrf a hae] at hsrc
      rcases hsrc with h0 | ⟨w₀, hw₀, hbw⟩
      · exact TransGen.single (Or.inr (Or.inr ⟨x, haG, hay, hb, Or.inl h0⟩))
      · have hw₀e : w₀ ≠ e := fun h' => he (h' ▸ (hG.mrf_mem _ _ hw₀).1)
        rw [hcox] at hbw
        cases s with
        | init =>
          have h' : (e :: G.co x).Before w₀ e := hbw
          rw [List.before_cons_iff] at h'
          rcases h' with ⟨h1, -⟩ | ⟨-, h2, -⟩
          · exact absurd h1.symm hw₀e
          · exact absurd rfl h2
        | w p =>
          rcases hbs with h0 | ⟨p', hp', hpb⟩
          · cases h0
          · rw [← MSrc.w.inj hp'] at hpb
            have hwb : (G.co x).Before w₀ b := by
              rcases (List.before_insertAfter_new_right (hpx p rfl) (hcoe x)).mp hbw with
                rfl | hwp
              · exact hpb
              · exact hwp.trans hpb
            exact TransGen.single (Or.inr (Or.inr ⟨x, haG, hay, hb, Or.inr ⟨w₀, hw₀, hwb⟩⟩))
  have hacyc : Maz.Acyclic (G.addAt e s).hbStep := by
    refine Maz.Acyclic.of_insert (r := G.hbStep) (e := e) hc.1.2 (fun a b h hae hbe => ?_) ?_ ?_
    · rcases h with h | ⟨y, h⟩ | ⟨y, ha, hay, hb, hsrc⟩
      · exact Or.inl ((hG.porfStep_add_cases hidx
          (show (G.add e none none none).porfStep a b from h)).resolve_right hbe)
      · exact Or.inr (Or.inl ⟨y, (hbef y a b hae hbe).mp h⟩)
      · refine Or.inr (Or.inr ⟨y, (hev a hae).mp ha, hay, (hmemco y b hbe).mp hb, ?_⟩)
        rw [hmrf a hae] at hsrc
        rcases hsrc with h0 | ⟨w₀, hw₀, hwb⟩
        · exact Or.inl h0
        · have hw₀e : w₀ ≠ e := fun h' => he (h' ▸ (hG.mrf_mem _ _ hw₀).1)
          exact Or.inr ⟨w₀, hw₀, (hbef y w₀ b hw₀e hbe).mp hwb⟩
    · intro h
      obtain ⟨hb, -⟩ := hout e h
      exact hcoe x hb
    · intro a b hae hbe ha hb hba
      obtain ⟨hbx, hbs⟩ := hout b hb
      exact hc.1.2 a (TransGen.trans_left (hin a b hae ha hbx hbs) hba)
  refine ⟨s, hv, ⟨hG.addAt_of_add he s hwadd, hacyc⟩, ?_⟩
  -- atomicity
  have hA := addLike_graph_addAt hG hidx s
  intro q m hqm s' hs' y hy
  by_cases hme : m = e
  · rw [hme] at hqm hy ⊢
    have hq : q ∈ G.events :=
      (Finset.mem_insert.mp hqm.1).resolve_left fun h => hqm.2.2.2.2.1.not_isWrite (h ▸ hx.isWrite)
    have hqr : q = r := hG.idx_inj q hq r hr (hqm.2.2.1.symm.trans hret) (by
      have := hqm.2.2.2.1
      omega)
    have hre : r ≠ e := fun h => he (h ▸ hr)
    rw [hqr, hmrf r hre, hrs] at hs'
    rw [← Option.some.inj hs', ← hx.loc_eq hy]
    exact Graph.ImmCo.placeAfter_self hpx hcox
  · have hold : P.RMW G q m := hA.rmw_old P hG hqm hme
    have hqe : q ≠ e := fun h => he (h ▸ hold.1)
    have hs'G : G.mrf q = some s' := (hmrf q hqe).symm.trans hs'
    have hne : s' ≠ s := fun h => hfree ⟨q, m, hold, h ▸ hs'G⟩
    have hI := hc.2 q m hold s' hs'G y hy
    by_cases hey : e.IsWriteOf y
    · exact hI.of_co_placeAfter hne (by rw [hco', if_pos hey])
    · exact hI.of_co_eq (by rw [hco', if_neg hey])

end Mixed.Pf
