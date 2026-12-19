import Mazurkiewicz.Mixed.Proof.MboxDefs
import Mazurkiewicz.Mixed.Proof.MixExec

/-!
# Mailbox messages: the model

* `transGen_bypass`: a path of a relation extended by one event `e`, between events other than
  `e`, is a path of the old relation if every two-step path through `e` is.
* `Wf.addAt_src`: a write placed directly after the source of the read that precedes it in its
  thread gives an SC graph in which every `hb` path between old events is old.
* Conditions (b), (c) for a fixed order on sends (`bc_sink_rel`, `bc_add_recv_rel`,
  `bc_restrict_fix`): an extension by a `porf`-sink that reads no send, an extension by a receive
  whose source has no unread matching predecessor, a restriction to a `porf`-closed set.
* The mailbox order (`MboxOrd`): restriction (`MboxOrd.restrict`), end-extension (`extOrd`,
  `MboxOrd.add_sink`), the exclusive placement (`MboxOrd.addAt_src`).
* The clauses of `ConsAll` and `Model.all` (SC with all four models). A blocking receive takes a
  minimal unread matching send: for the order of the mailbox if it is a mailbox receive, for
  `porf` otherwise. The placement of a write anywhere in `co` is not a preservation obligation of
  the interface (ordinary additions and write revisits test the consistency of their result);
  the obligation for exclusive writes is `ConsAll.addAt_src`.
* The bridge: on an embedded Must graph, `Mbox` is Must's mailbox condition and `ConsAll` is
  Must's `Model.comb` consistency. Conservativity: without mailbox sends, `ConsAll` is `ConsMix`
  and the search is that of `Model.mix`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-- A path between events other than `e` bypasses `e`. -/
theorem transGen_bypass {α : Type*} {r r' : α → α → Prop} {e : α}
    (hsub : ∀ a b, r' a b → a ≠ e → b ≠ e → r a b) (hirr : ¬ r' e e)
    (hthru : ∀ a b, a ≠ e → b ≠ e → r' a e → r' e b → TransGen r a b) {x y : α} (hx : x ≠ e)
    (hy : y ≠ e) (h : TransGen r' x y) : TransGen r x y := by
  have key : ∀ z, TransGen r' x z →
      (z ≠ e ∧ TransGen r x z) ∨ (z = e ∧ ∃ a, a ≠ e ∧ ReflTransGen r x a ∧ r' a e) := by
    intro z hz
    induction hz with
    | @single z h =>
      by_cases hz : z = e
      · exact Or.inr ⟨hz, x, hx, ReflTransGen.refl, hz ▸ h⟩
      · exact Or.inl ⟨hz, TransGen.single (hsub _ _ h hx hz)⟩
    | @tail c d _ hcd ih =>
      rcases ih with ⟨hc, h1⟩ | ⟨hc, a, ha, h1, h2⟩
      · by_cases hd : d = e
        · exact Or.inr ⟨hd, c, hc, h1.to_reflTransGen, hd ▸ hcd⟩
        · exact Or.inl ⟨hd, h1.tail (hsub _ _ hcd hc hd)⟩
      · subst hc
        by_cases hd : d = c
        · subst hd; exact absurd hcd hirr
        · refine Or.inl ⟨hd, ?_⟩
          have h3 := hthru a d ha hd h2 hcd
          rcases reflTransGen_iff_eq_or_transGen.mp h1 with h | h
          · subst h; exact h3
          · exact h.trans h3
  rcases key y h with ⟨-, h1⟩ | ⟨h1, -⟩
  · exact h1
  · exact absurd h1 hy

namespace Ev

/-- Two sends that match one receive have the same model. -/
theorem sendOf_of_matches {s s' e : Ev Q} {m : Comm} (h : s.Matches e) (h' : s'.Matches e)
    (hm : s.SendOf m) : s'.SendOf m := by
  rcases s with ⟨ts, is, (ls | as)⟩ <;> rcases e with ⟨te, ie, (le | ae)⟩ <;>
    simp only [Matches] at h
  rcases s' with ⟨ts', is', (ls' | as')⟩ <;> simp only [Matches] at h'
  simp only [SendOf, Lab.LiftM] at hm ⊢
  rw [Must.Ev.matches_iff] at h h'
  exact ⟨h'.1, h'.2.2.2.2.trans (h.2.2.2.2.symm.trans hm.2)⟩

end Ev

/-! ### The exclusive placement -/

/-- The placement of a write directly after the source of the read that precedes it in its
thread: the result is SC, and every `hb` path between old events is an `hb` path of the graph. -/
theorem Graph.Wf.addAt_src {G : Graph Q} {r e : Ev Q} {x : Loc} {s : MSrc Q} (hG : G.Wf)
    (hsc : Model.ConsSC G) (hidx : e.idx = G.cnt e.tid) (hr : r ∈ G.events) (hrx : r.IsReadOf x)
    (hret : e.tid = r.tid) (hrei : e.idx = r.idx + 1) (hx : e.IsWriteOf x)
    (hrs : G.mrf r = some s) :
    ValidPos G x s ∧ Model.ConsSC (G.addAt e s) ∧
      ∀ a b, a ≠ e → b ≠ e → TransGen (G.addAt e s).hbStep a b → TransGen G.hbStep a b := by
  have he : e ∉ G.events := hG.not_mem_of_idx_eq_cnt hidx
  have hcoe : ∀ y, e ∉ G.co y := fun y h => he (hG.co_sub h)
  have hv : ValidPos G x s := by
    cases s with
    | init => trivial
    | w p =>
      obtain ⟨hp, y, hry, hpy⟩ := hG.mrf_mem _ _ hrs
      rw [hrx.loc_eq hry]
      exact (hG.co_mem y p).mpr ⟨hp, hpy⟩
  have hpx : ∀ p, s = .w p → p ∈ G.co x := fun p h => by rw [h] at hv; exact hv
  have hco' : ∀ y, (G.addAt e s).co y =
      @ite _ (e.IsWriteOf y) (Ev.instDecidablePredIsWriteOf y e) (placeAfter (G.co y) e s) (G.co y) :=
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
  have hwadd : (G.add e none none none).Wf := ((Model.sc : Model Q).ext_write G e x hsc hidx hx).1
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
  have hsub : ∀ a b, (G.addAt e s).hbStep a b → a ≠ e → b ≠ e → G.hbStep a b := by
    intro a b h hae hbe
    rcases h with h | ⟨y, h⟩ | ⟨y, ha, hay, hb, hsrc⟩
    · exact Or.inl ((hG.porfStep_add_cases hidx
        (show (G.add e none none none).porfStep a b from h)).resolve_right hbe)
    · exact Or.inr (Or.inl ⟨y, (hbef y a b hae hbe).mp h⟩)
    · refine Or.inr (Or.inr ⟨y, (hev a hae).mp ha, hay, (hmemco y b hbe).mp hb, ?_⟩)
      rw [hmrf a hae] at hsrc
      rcases hsrc with h0 | ⟨w₀, hw₀, hwb⟩
      · exact Or.inl h0
      · have hw₀e : w₀ ≠ e := fun h' => he (h' ▸ (hG.mrf_mem _ _ hw₀).1)
        exact Or.inr ⟨w₀, hw₀, (hbef y w₀ b hw₀e hbe).mp hwb⟩
  have hirr : ¬ (G.addAt e s).hbStep e e := by
    intro h
    obtain ⟨hb, -⟩ := hout e h
    exact hcoe x hb
  have hthru : ∀ a b, a ≠ e → b ≠ e → (G.addAt e s).hbStep a e → (G.addAt e s).hbStep e b →
      TransGen G.hbStep a b := by
    intro a b hae _ ha hb
    obtain ⟨hbx, hbs⟩ := hout b hb
    exact hin a b hae ha hbx hbs
  have hacyc : Maz.Acyclic (G.addAt e s).hbStep := by
    refine Maz.Acyclic.of_insert (r := G.hbStep) (e := e) hsc.2
      (fun a b h hae hbe => hsub a b h hae hbe) hirr ?_
    intro a b hae hbe ha hb hba
    exact hsc.2 a (TransGen.trans_left (hthru a b hae hbe ha hb) hba)
  exact ⟨hv, ⟨hG.addAt_of_add he s hwadd, hacyc⟩,
    fun a b hae hbe h => transGen_bypass hsub hirr hthru hae hbe h⟩

/-! ### Conditions (b), (c) for a fixed order -/

namespace Graph

variable {G G' : Graph Q} {e : Ev Q}

/-- An extension of `G` by a `porf`-sink `e` that reads no send keeps (b), (c), for orders `so` of
`G` and `so'` of the extension that agree on old events and put `e` before no event. -/
theorem bc_sink_rel {so so' : Ev Q → Ev Q → Prop} (hG : G.Wf) (he : e ∉ G.events)
    (hev : G'.events = insert e G.events) (hrf : ∀ r, r ≠ e → G'.rf r = G.rf r)
    (hrfe : ∀ s, G'.rf e ≠ some (.snd s)) (hst' : ∀ b, ¬ G'.porfStep e b)
    (hso : ∀ a b, so' a b → b ≠ e → a ≠ e ∧ so a b)
    (hB : G.CondB so) (hC : G.CondC so) : G'.CondB so' ∧ G'.CondC so' := by
  have hmem : ∀ {x : Ev Q}, x ∈ G'.events → x ≠ e → x ∈ G.events := fun hx hxe => by
    rw [hev, Finset.mem_insert] at hx
    exact hx.resolve_left hxe
  have hne : ∀ x ∈ G.events, x ≠ e := fun x hx h' => he (h' ▸ hx)
  have hrd : ∀ r s, G'.rf r = some (.snd s) → r ≠ e ∧ G.rf r = some (.snd s) := by
    intro r s hr
    have hre : r ≠ e := by rintro rfl; exact hrfe s hr
    exact ⟨hre, (hrf r hre) ▸ hr⟩
  refine ⟨fun s' hs' s hs r hr ⟨hso', hd, hr', hv⟩ => ?_,
    fun r hr q hq s' hs' s hs ⟨hpo, hq', hso', hd, hr', hv⟩ => ?_⟩
  · obtain ⟨hre, hrG⟩ := hrd r s hr'
    have hsG := hG.rf_mem r s hrG
    obtain ⟨hs'e, hsoG⟩ := hso s' s hso' (hne s hsG)
    obtain ⟨hs'm, hs'S, hs'u⟩ := (mem_US _).mp hs'
    have hs'U : s' ∈ G.US := (mem_US _).mpr ⟨hmem hs'm hs'e, hs'S, fun q hq h' =>
      hs'u q (by rw [hev]; exact Finset.mem_insert_of_mem hq) (by rw [hrf q (hne q hq)]; exact h')⟩
    exact hB s' hs'U s hsG r (hmem hr hre) ⟨hsoG, hd, hrG, hv⟩
  · obtain ⟨hre, hrG⟩ := hrd r s hr'
    obtain ⟨hqe, hqG⟩ := hrd q s' hq'
    have hsG := hG.rf_mem r s hrG
    have hs'G := hG.rf_mem q s' hqG
    obtain ⟨-, hsoG⟩ := hso s' s hso' (hne s hsG)
    obtain ⟨-, hpo'⟩ := po_sink hev hst' hpo
    exact hC r (hmem hr hre) q (hmem hq hqe) s' hs'G s hsG ⟨hpo' hqe, hqG, hsoG, hd, hrG, hv⟩

/-- A fresh receive reading an unread send `s` keeps (b), (c) if no unread send to the
destination of `s` whose value the receive accepts is before `s`. -/
theorem bc_add_recv_rel {so so' : Ev Q → Ev Q → Prop} {s : Ev Q} (hG : G.Wf)
    (hidx : e.idx = G.cnt e.tid) (hsU : s ∈ G.US)
    (hso : ∀ a b, so' a b → b ≠ e → a ≠ e ∧ so a b)
    (hmin : ∀ s₁ ∈ G.US, so s₁ s → s₁.dst? = s.dst? → s₁.ValMatches e → False)
    (hB : G.CondB so) (hC : G.CondC so) :
    (G.add e (some (.snd s)) none none).CondB so' ∧ (G.add e (some (.snd s)) none none).CondC so' := by
  have he := hG.not_mem_of_idx_eq_cnt hidx
  have hne : ∀ x ∈ G.events, x ≠ e := fun x hx h' => he (h' ▸ hx)
  have hsG : s ∈ G.events := ((mem_US _).mp hsU).1
  refine ⟨?_, ?_⟩
  · intro s₁ hs₁ s₂ hs₂ r hr ⟨hso₁, hd, hr', hv⟩
    by_cases hre : r = e
    · subst hre
      rw [add_rf, Function.update_self] at hr'
      cases hr'
      obtain ⟨hs₁e, hsoG⟩ := hso s₁ s hso₁ (hne s hsG)
      have hs₁G := mem_of_mem_add ((mem_US _).mp hs₁).1 hs₁e
      exact hmin s₁ (mem_US_of_add he hs₁ hs₁G) hsoG hd hv
    · rw [add_rf, Function.update_of_ne hre] at hr'
      have hs₂G := hG.rf_mem r s₂ hr'
      obtain ⟨hs₁e, hsoG⟩ := hso s₁ s₂ hso₁ (hne s₂ hs₂G)
      have hs₁G := mem_of_mem_add ((mem_US _).mp hs₁).1 hs₁e
      exact hB s₁ (mem_US_of_add he hs₁ hs₁G) s₂ hs₂G r (mem_of_mem_add hr hre) ⟨hsoG, hd, hr', hv⟩
  · intro r hr q hq s₁ hs₁ s₂ hs₂ ⟨hpo, hq', hso₁, hd, hr', hv⟩
    have hre : r ≠ e := by
      rintro rfl
      exact hG.not_po_add_fresh hidx q hpo
    rw [add_rf, Function.update_of_ne hre] at hr'
    have hs₂G := hG.rf_mem r s₂ hr'
    have hrG := mem_of_mem_add hr hre
    obtain ⟨-, hsoG⟩ := hso s₁ s₂ hso₁ (hne s₂ hs₂G)
    by_cases hqe : q = e
    · subst hqe
      rw [add_rf, Function.update_self] at hq'
      cases hq'
      exact hB s hsU s₂ hs₂G r hrG ⟨hsoG, hd, hr', hv⟩
    · rw [add_rf, Function.update_of_ne hqe] at hq'
      exact hC r hrG q (mem_of_mem_add hq hqe) s₁ (hG.rf_mem q s₁ hq') s₂ hs₂G
        ⟨po_add_of_ne hpo hre hqe, hq', hsoG, hd, hr', hv⟩

/-- Restriction to a `porf`-closed set keeps (b), (c) for a fixed order. -/
theorem bc_restrict_fix {so : Ev Q → Ev Q → Prop} (hG : G.Wf) {E : Finset (Ev Q)}
    (hE : G.Closed E) (hB : G.CondB so) (hC : G.CondC so) :
    (G.restrict E).CondB so ∧ (G.restrict E).CondC so := by
  refine ⟨fun s' hs' s hs r hr ⟨hso, hd, hr', hv⟩ => ?_,
    fun r hr q hq s' hs' s hs ⟨hrq, hq', hso, hd, hr', hv⟩ => ?_⟩
  · obtain ⟨hrG, hrE⟩ := restrict_rf_eq_some hr'
    obtain ⟨hs'm, hs'S, hs'u⟩ := (mem_US _).mp hs'
    have hs'G := (Finset.mem_inter.mp hs'm).1
    have hsG := (Finset.mem_inter.mp hs).1
    have hrGm := (Finset.mem_inter.mp hr).1
    by_cases hU : s' ∈ G.US
    · exact hB s' hU s hsG r hrGm ⟨hso, hd, hrG, hv⟩
    · obtain ⟨q, hqG, hq⟩ : ∃ q ∈ G.events, G.rf q = some (.snd s') := by
        by_contra hn
        push Not at hn
        exact hU ((mem_US _).mpr ⟨hs'G, hs'S, hn⟩)
      have hqE : q ∉ E := fun hqE => hs'u q (Finset.mem_inter.mpr ⟨hqG, hqE⟩) (by
        simp only [restrict_rf, hqE, ↓reduceIte]; exact hq)
      have ht : q.tid = r.tid := by
        have h1 := (hG.rf_match q s' hq).dst
        have h2 := (hG.rf_match r s hrG).dst
        rw [hd, h2] at h1
        exact (Option.some.inj h1).symm
      have hqr : q ≠ r := fun h' => hqE (h' ▸ hrE)
      have hidx : q.idx ≠ r.idx := fun h' => hqr (hG.idx_inj q hqG r hrGm ht h')
      rcases Nat.lt_or_gt_of_ne hidx with hlt | hlt
      · have := (G.closed_iff_porf E).mp hE (TransGen.single (Or.inl ⟨hqG, hrGm, ht, hlt⟩)) hr
        exact hqE (Finset.mem_inter.mp this).2
      · exact hC r hrGm q hqG s' hs'G s hsG ⟨⟨hrGm, hqG, ht.symm, hlt⟩, hq, hso, hd, hrG, hv⟩
  · obtain ⟨hrG, -⟩ := restrict_rf_eq_some hr'
    obtain ⟨hqG, -⟩ := restrict_rf_eq_some hq'
    exact hC r (Finset.mem_inter.mp hr).1 q (Finset.mem_inter.mp hq).1 s'
      (Finset.mem_inter.mp hs').1 s (Finset.mem_inter.mp hs).1
      ⟨po_restrict hrq, hqG, hso, hd, hrG, hv⟩

/-! ### The mailbox order -/

/-- The extension of an order by a new event placed last. -/
def extOrd (e : Ev Q) (L : Ev Q → Ev Q → Prop) (a b : Ev Q) : Prop :=
  (a ≠ e ∧ b ≠ e ∧ L a b) ∨ (a ≠ e ∧ b = e)

theorem MboxOrd.restrict {L : Ev Q → Ev Q → Prop} (hL : G.MboxOrd L) (E : Finset (Ev Q)) :
    (G.restrict E).MboxOrd L := by
  have hms : ∀ a, (G.restrict E).MboxSend a → G.MboxSend a :=
    fun a ha => ⟨(Finset.mem_inter.mp ha.1).1, ha.2⟩
  exact ⟨fun a ha => hL.irrefl a (hms a ha),
    fun a b c ha hb hc => hL.trans a b c (hms a ha) (hms b hb) (hms c hc),
    fun a b ha hb => hL.total a b (hms a ha) (hms b hb),
    fun a b ha hb h => hL.hb a b (hms a ha) (hms b hb) (hb_restrict_le E h)⟩

variable {src : Option (Src Q)} {msrc : Option (MSrc Q)} {out : Option Val}

/-- An extension by an `hb`-sink: the order with the new event last. -/
theorem MboxOrd.add_sink {L : Ev Q → Ev Q → Prop} (hG : G.Wf) (hidx : e.idx = G.cnt e.tid)
    (hL : G.MboxOrd L) (hsrc : ∀ s, src = some (.snd s) → s ∈ G.events)
    (hmsrc : msrc = none ∨ ∃ x, e.IsReadOf x ∧ msrc = some (G.maxWrite x)) :
    (G.add e src msrc out).MboxOrd (extOrd e L) := by
  have hsink := hG.not_hbStep_add_left (out := out) hidx hsrc hmsrc
  have hms : ∀ a, (G.add e src msrc out).MboxSend a → a ≠ e → G.MboxSend a := fun a ha hae =>
    ⟨mem_of_mem_add ha.1 hae, ha.2⟩
  have hnot : ∀ b, ¬ TransGen (G.add e src msrc out).hbStep e b := fun b h => by
    obtain ⟨c, hc, -⟩ := TransGen.head'_iff.mp h
    exact hsink c hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro a ha (⟨hae, -, h⟩ | ⟨hae, h⟩)
    · exact hL.irrefl a (hms a ha hae) h
    · exact hae h
  · rintro a b c ha hb hc (⟨hae, hbe, hab⟩ | ⟨hae, hbe⟩) (⟨hbe', hce, hbc⟩ | ⟨hbe', hce⟩)
    · exact Or.inl ⟨hae, hce, hL.trans a b c (hms a ha hae) (hms b hb hbe) (hms c hc hce) hab hbc⟩
    · exact Or.inr ⟨hae, hce⟩
    · exact absurd hbe hbe'
    · exact absurd hbe hbe'
  · intro a b ha hb hne
    by_cases hae : a = e
    · subst hae
      exact Or.inr (Or.inr ⟨fun h => hne h.symm, rfl⟩)
    · by_cases hbe : b = e
      · exact Or.inl (Or.inr ⟨hae, hbe⟩)
      · rcases hL.total a b (hms a ha hae) (hms b hb hbe) hne with h | h
        · exact Or.inl (Or.inl ⟨hae, hbe, h⟩)
        · exact Or.inr (Or.inl ⟨hbe, hae, h⟩)
  · intro a b ha hb h
    have hae : a ≠ e := by rintro rfl; exact hnot b h
    by_cases hbe : b = e
    · exact Or.inr ⟨hae, hbe⟩
    · have h' := (Maz.transGen_of_sink (r := G.hbStep) (e := e) (fun x y hxy => by
        by_cases hxe : x = e
        · subst hxe; exact absurd hxy (hsink y)
        · exact hG.hbStep_add_cases hidx hxy hxe) hsink h).resolve_right hbe
      exact Or.inl ⟨hae, hbe, hL.hb a b (hms a ha hae) (hms b hb hbe) h'⟩

/-- `soMbox` of the extended order agrees with `soMbox` on old events. -/
theorem soMbox_extOrd {L : Ev Q → Ev Q → Prop} {a b : Ev Q} (h : soMbox (extOrd e L) a b)
    (hb : b ≠ e) : a ≠ e ∧ soMbox L a b := by
  obtain ⟨h1, h2, (⟨hae, -, h⟩ | ⟨-, hbe⟩)⟩ := h
  · exact ⟨hae, h1, h2, h⟩
  · exact absurd hbe hb

/-- The exclusive placement keeps the order. -/
theorem MboxOrd.addAt_src {L : Ev Q → Ev Q → Prop} {s : MSrc Q} (hL : G.MboxOrd L)
    (hes : ¬ e.SendOf .mbox)
    (hbyp : ∀ a b, a ≠ e → b ≠ e → TransGen (G.addAt e s).hbStep a b → TransGen G.hbStep a b) :
    (G.addAt e s).MboxOrd L := by
  have hms : ∀ a, (G.addAt e s).MboxSend a → G.MboxSend a ∧ a ≠ e := fun a ha => by
    have hae : a ≠ e := by rintro rfl; exact hes ha.2
    have h1 : a ∈ insert e G.events := ha.1
    exact ⟨⟨(Finset.mem_insert.mp h1).resolve_left hae, ha.2⟩, hae⟩
  exact ⟨fun a ha => hL.irrefl a (hms a ha).1,
    fun a b c ha hb hc => hL.trans a b c (hms a ha).1 (hms b hb).1 (hms c hc).1,
    fun a b ha hb => hL.total a b (hms a ha).1 (hms b hb).1,
    fun a b ha hb h => hL.hb a b (hms a ha).1 (hms b hb).1
      (hbyp a b (hms a ha).2 (hms b hb).2 h)⟩

end Graph

/-! ### The clauses of `ConsAll` -/

namespace Graph

variable {G : Graph Q} {e : Ev Q} {src : Option (Src Q)} {msrc : Option (MSrc Q)} {out : Option Val}

theorem ConsAll.mix (hc : G.ConsAll) : G.ConsMix := ⟨hc.1, hc.2.1, hc.2.2.1⟩

theorem ConsAll.wf (hc : G.ConsAll) : G.Wf := hc.1.1

theorem consAll_empty : (Graph.empty : Graph Q).ConsAll := by
  have h := (Model.mix : Model Q).empty
  refine ⟨h.1, h.2.1, h.2.2, fun _ _ => False, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact fun a ha => absurd ha.1 (by simp [Graph.empty])
  · exact fun a _ _ ha => absurd ha.1 (by simp [Graph.empty])
  · exact fun a _ ha => absurd ha.1 (by simp [Graph.empty])
  · exact fun a _ ha => absurd ha.1 (by simp [Graph.empty])
  · intro s' hs'; simp [Graph.US, Graph.empty] at hs'
  · intro r hr; simp [Graph.empty] at hr

/-- An extension by an `hb`-sink that reads no send keeps the mailbox condition. -/
theorem Mbox.add_sink (hG : G.Wf) (hidx : e.idx = G.cnt e.tid) (hc : G.Mbox)
    (hsrc : ∀ s, src ≠ some (.snd s))
    (hmsrc : msrc = none ∨ ∃ x, e.IsReadOf x ∧ msrc = some (G.maxWrite x)) :
    (G.add e src msrc out).Mbox := by
  obtain ⟨L, hL, hB, hC⟩ := hc
  have hsink := hG.not_hbStep_add_left (out := out) hidx (fun s h => (hsrc s h).elim) hmsrc
  have hbc := bc_sink_rel (G' := G.add e src msrc out) (so := soMbox L) (so' := soMbox (extOrd e L))
    hG (hG.not_mem_of_idx_eq_cnt hidx) rfl
    (fun r hr => by rw [add_rf, Function.update_of_ne hr])
    (fun s h' => by rw [add_rf, Function.update_self] at h'; exact hsrc s h')
    (fun b h => hsink b (Or.inl h)) (fun a b h hb => soMbox_extOrd h hb) hB hC
  exact ⟨extOrd e L, hL.add_sink hG hidx (fun s h => (hsrc s h).elim) hmsrc, hbc.1, hbc.2⟩

theorem ConsAll.ext_send (hc : G.ConsAll) (hidx : e.idx = G.cnt e.tid) (hS : e.IsSend) :
    (G.add e none none none).ConsAll := by
  obtain ⟨h1, h2, h3⟩ := (Model.mix : Model Q).ext_send G e hc.mix hidx hS
  exact ⟨h1, h2, h3, hc.2.2.2.add_sink hc.wf hidx (fun _ h => by cases h) (Or.inl rfl)⟩

theorem ConsAll.ext_loc (hc : G.ConsAll) (hidx : e.idx = G.cnt e.tid) (hL : e.IsLoc) :
    (G.add e none none none).ConsAll := by
  obtain ⟨h1, h2, h3⟩ := (Model.mix : Model Q).ext_loc G e hc.mix hidx hL
  exact ⟨h1, h2, h3, hc.2.2.2.add_sink hc.wf hidx (fun _ h => by cases h) (Or.inl rfl)⟩

theorem ConsAll.ext_nd {v : Val} (hc : G.ConsAll) (hidx : e.idx = G.cnt e.tid) (hN : e.IsND)
    (hv : v ∈ e.ndSet) : (G.add e none none (some v)).ConsAll := by
  obtain ⟨h1, h2, h3⟩ := (Model.mix : Model Q).ext_nd G e v hc.mix hidx hN hv
  exact ⟨h1, h2, h3, hc.2.2.2.add_sink hc.wf hidx (fun _ h => by cases h) (Or.inl rfl)⟩

theorem ConsAll.ext_bot (hc : G.ConsAll) (hidx : e.idx = G.cnt e.tid) (hNB : e.IsRecvNB) :
    (G.add e (some .bot) none none).ConsAll := by
  obtain ⟨h1, h2, h3⟩ := (Model.mix : Model Q).ext_bot G e hc.mix hidx hNB
  exact ⟨h1, h2, h3, hc.2.2.2.add_sink hc.wf hidx (fun _ h => by cases h) (Or.inl rfl)⟩

theorem ConsAll.ext_read {x : Loc} (hc : G.ConsAll) (hidx : e.idx = G.cnt e.tid)
    (hx : e.IsReadOf x) : (G.add e none (some (G.maxWrite x)) none).ConsAll := by
  obtain ⟨h1, h2, h3⟩ := (Model.mix : Model Q).ext_read G e x hc.mix hidx hx
  exact ⟨h1, h2, h3, hc.2.2.2.add_sink hc.wf hidx (fun _ h => by cases h) (Or.inr ⟨x, hx, rfl⟩)⟩

theorem ConsAll.ext_write {x : Loc} (hc : G.ConsAll) (hidx : e.idx = G.cnt e.tid)
    (hx : e.IsWriteOf x) : (G.add e none none none).ConsAll := by
  obtain ⟨h1, h2, h3⟩ := (Model.mix : Model Q).ext_write G e x hc.mix hidx hx
  exact ⟨h1, h2, h3, hc.2.2.2.add_sink hc.wf hidx (fun _ h => by cases h) (Or.inl rfl)⟩

/-- Restriction to a `porf`-closed set: the order restricts. -/
theorem ConsAll.restrict (hc : G.ConsAll) {E : Finset (Ev Q)} (hE : G.Closed E) :
    (G.restrict E).ConsAll := by
  obtain ⟨h1, h2, h3⟩ := (Model.mix : Model Q).prefixClosed G E hc.mix hE
  obtain ⟨L, hL, hB, hC⟩ := hc.2.2.2
  have hbc := bc_restrict_fix hc.wf hE hB hC
  exact ⟨h1, h2, h3, L, hL.restrict E, hbc.1, hbc.2⟩

/-- A fresh blocking receive has a consistent source: a minimal unread matching send, for the
order of the mailbox if it is a mailbox receive, for `porf` otherwise; or every matching send is
read. -/
theorem ConsAll.ext_recvB (hc : G.ConsAll) (hidx : e.idx = G.cnt e.tid) (hB : e.IsRecvB) :
    (∃ s ∈ G.S, (G.add e (some (.snd s)) none none).ConsAll) ∨
      (∀ s ∈ G.S, s.Matches e → ∃ r ∈ G.events, G.rf r = some (.snd s)) := by
  classical
  have hG := hc.wf
  obtain ⟨hsc, hP, hD, L, hL, hBm, hCm⟩ := hc
  by_cases hex : ∃ s ∈ G.US, s.Matches e
  · let R : Ev Q → Ev Q → Prop := fun a b =>
      (a.SendOf .mbox ∧ L a b) ∨ (¬ a.SendOf .mbox ∧ G.porf a b)
    let U := G.US.filter (fun s => s.Matches e)
    have hU : ∀ a ∈ U, a ∈ G.US ∧ a.Matches e := fun a ha => Finset.mem_filter.mp ha
    have hms : ∀ a ∈ U, a.SendOf .mbox → G.MboxSend a :=
      fun a ha hm => ⟨((mem_US _).mp (hU a ha).1).1, hm⟩
    have hsame : ∀ a ∈ U, ∀ b ∈ U, a.SendOf .mbox → b.SendOf .mbox :=
      fun a ha b hb hm => Ev.sendOf_of_matches (hU a ha).2 (hU b hb).2 hm
    obtain ⟨s, hsF, hmin⟩ := Must.exists_min_of_strict U R
      (fun a ha => by
        rintro (⟨hm, h⟩ | ⟨-, h⟩)
        · exact hL.irrefl a (hms a ha hm) h
        · exact hG.porf_irrefl a h)
      (fun a ha b hb c hc => by
        rintro (⟨hma, hab⟩ | ⟨hma, hab⟩) (⟨hmb, hbc⟩ | ⟨hmb, hbc⟩)
        · exact Or.inl ⟨hma, hL.trans a b c (hms a ha hma) (hms b hb hmb)
            (hms c hc (hsame b hb c hc hmb)) hab hbc⟩
        · exact absurd (hsame a ha b hb hma) hmb
        · exact absurd (hsame b hb a ha hmb) hma
        · exact Or.inr ⟨hma, TransGen.trans hab hbc⟩)
      (by obtain ⟨s, hs, hm⟩ := hex; exact ⟨s, Finset.mem_filter.mpr ⟨hs, hm⟩⟩)
    obtain ⟨hsU, hsm⟩ := hU s hsF
    have hsG : s ∈ G.events := ((mem_US _).mp hsU).1
    have hst := fun a b => hG.porfStep_add_cases (src := some (.snd s)) (msrc := none)
      (out := none) hidx (a := a) (b := b)
    have hst' := hG.not_porfStep_add_left (src := some (.snd s)) (msrc := none) (out := none) hidx
      (fun s' h' => by cases h'; exact hsG) (fun _ h' => by cases h')
    have hinU : ∀ s₁ ∈ G.US, ∀ m, s₁.SendOf m → s.SendOf m → s₁.dst? = s.dst? →
        s₁.ValMatches e → s₁ ∈ U := fun s₁ hs₁ m h1 h2 hd hv =>
      Finset.mem_filter.mpr ⟨hs₁, Ev.matches_of_kind hsm h1 h2 hd hv⟩
    have hbP := bc_add_recv_rel (so := G.soP2P) (so' := (G.add e (some (.snd s)) none none).soP2P)
      hG hidx hsU
      (fun a b h hb => ⟨(ordOK_soP2P.sink G _ e rfl hst hst' a b h).1,
        (ordOK_soP2P.sink G _ e rfl hst hst' a b h).2 hb⟩)
      (fun s₁ hs₁ hso hd hv => hmin s₁ (hinU s₁ hs₁ .p2p hso.1 hso.2.1 hd hv)
        (Or.inr ⟨(fun hm => by cases Ev.SendOf.unique hso.1 hm), TransGen.single (Or.inl hso.2.2)⟩))
      hP.1 hP.2
    have hbD := bc_add_recv_rel (so := G.soCD) (so' := (G.add e (some (.snd s)) none none).soCD)
      hG hidx hsU
      (fun a b h hb => ⟨(ordOK_soCD.sink G _ e rfl hst hst' a b h).1,
        (ordOK_soCD.sink G _ e rfl hst hst' a b h).2 hb⟩)
      (fun s₁ hs₁ hso hd hv => hmin s₁ (hinU s₁ hs₁ .cd hso.1 hso.2.1 hd hv)
        (Or.inr ⟨(fun hm => by cases Ev.SendOf.unique hso.1 hm), hso.2.2⟩))
      hD.1 hD.2
    have hbM := bc_add_recv_rel (so := soMbox L) (so' := soMbox (extOrd e L)) hG hidx hsU
      (fun a b h hb => soMbox_extOrd h hb)
      (fun s₁ hs₁ hso hd hv => hmin s₁ (hinU s₁ hs₁ .mbox hso.1 hso.2.1 hd hv)
        (Or.inl ⟨hso.1, hso.2.2⟩))
      hBm hCm
    refine Or.inl ⟨s, (mem_S _).mpr ⟨hsG, ((mem_US _).mp hsU).2.1⟩, ?_, hbP, hbD,
      extOrd e L, hL.add_sink hG hidx (fun s' h' => by cases h'; exact hsG) (Or.inl rfl),
      hbM.1, hbM.2⟩
    exact Model.ext_aux hsc hidx (by simp [hB.isRecv]) (by simp)
      (fun s' h' => by cases h'; exact ⟨hsU, hsm⟩) (Or.inl rfl)
      (by simpa using fun h => Ev.IsRead.not_liftM h hB) (by simp [hB.isRecv.not_isND])
      (by simp)
  · refine Or.inr fun s hs hm => ?_
    by_contra hn
    push Not at hn
    exact hex ⟨s, (mem_US _).mpr ⟨((mem_S _).mp hs).1, ((mem_S _).mp hs).2, hn⟩, hm⟩

/-- The exclusive placement: a write placed directly after the source of the read that precedes
it in its thread, in a consistent graph, gives a consistent graph. (A placement elsewhere in `co`
can order old mailbox sends through a `co` edge and is not preserved in general.) -/
theorem ConsAll.addAt_src {r : Ev Q} {x : Loc} {s : MSrc Q} (hc : G.ConsAll)
    (hidx : e.idx = G.cnt e.tid) (hr : r ∈ G.events) (hrx : r.IsReadOf x) (hret : e.tid = r.tid)
    (hrei : e.idx = r.idx + 1) (hx : e.IsWriteOf x) (hrs : G.mrf r = some s) :
    ValidPos G x s ∧ (G.addAt e s).ConsAll := by
  have hG := hc.wf
  obtain ⟨hv, hsc', hbyp⟩ := hG.addAt_src hc.1 hidx hr hrx hret hrei hx hrs
  obtain ⟨-, h2, h3⟩ := hc.mix.addAt hidx hsc'
  obtain ⟨L, hL, hB, hC⟩ := hc.2.2.2
  have hes : ¬ e.SendOf .mbox := fun h => hx.isWrite.not_isSend h.isSend
  have hbc := bc_sink_rel (G' := G.addAt e s) (so := soMbox L) (so' := soMbox L) hG
    (hG.not_mem_of_idx_eq_cnt hidx) rfl
    (fun r hr => by show Function.update G.rf e none r = _; rw [Function.update_of_ne hr])
    (fun s h' => by
      change Function.update G.rf e none e = _ at h'
      rw [Function.update_self] at h'
      cases h')
    (fun b h' => hG.not_porfStep_add_left (src := none) (msrc := none) (out := none) hidx
      (fun _ h => by cases h) (fun _ h => by cases h) b (porfStep_addAt_iff.mp h'))
    (fun a b h _ => ⟨fun hae => hes (hae ▸ h.1), h⟩) hB hC
  exact ⟨hv, hsc', h2, h3, L, hL.addAt_src hes hbyp, hbc.1, hbc.2⟩

end Graph

/-- **SC with all four models is a model.** -/
def Model.all : Model Q where
  cons := Graph.ConsAll
  wf := fun _ hc => hc.wf
  empty := Graph.consAll_empty
  prefixClosed := fun _ _ hc hE => hc.restrict hE
  ext_send := fun _ _ hc hidx hS => hc.ext_send hidx hS
  ext_loc := fun _ _ hc hidx hL => hc.ext_loc hidx hL
  ext_nd := fun _ _ _ hc hidx hN hv => hc.ext_nd hidx hN hv
  ext_bot := fun _ _ hc hidx hNB => hc.ext_bot hidx hNB
  ext_recvB := fun _ _ hc hidx hB => hc.ext_recvB hidx hB
  ext_read := fun _ _ _ hc hidx hx => hc.ext_read hidx hx
  ext_write := fun _ _ _ hc hidx hx => hc.ext_write hidx hx

/-! ### The bridge -/

section Bridge

variable {G : Must.Graph Q}

theorem hb_ofMust_iff (a b : Must.Ev Q) :
    (Graph.ofMust G).hb (Ev.ofMust a) (Ev.ofMust b) ↔ G.porf a b := by
  rw [← Graph.porf_ofMust_iff]
  unfold Graph.hb Graph.porf
  rw [show (Graph.ofMust G).hbStep = (Graph.ofMust G).porfStep from
    funext fun x => funext fun y => propext (Graph.hbStep_ofMust_iff x y)]

/-- On an embedded Must graph (no memory events, so `hb` is Must's `porf`), the mailbox condition
is Must's: one strict total order on the mailbox sends containing `porf`, (b), (c). -/
theorem mbox_ofMust_iff :
    (Graph.ofMust G).Mbox ↔ ∃ L, G.MboxOrd L ∧ G.BC (Must.Graph.soMbox L) := by
  have hms : ∀ a : Must.Ev Q, (Graph.ofMust G).MboxSend (Ev.ofMust a) ↔ G.MboxSend a :=
    fun a => and_congr (Graph.mem_ofMust_events a) Iff.rfl
  constructor
  · rintro ⟨L, hL, hB, hC⟩
    let L' : Must.Ev Q → Must.Ev Q → Prop := fun a b => L (Ev.ofMust a) (Ev.ofMust b)
    have hso : ∀ a b, Graph.soMbox L (Ev.ofMust a) (Ev.ofMust b) ↔ Must.Graph.soMbox L' a b :=
      fun _ _ => Iff.rfl
    refine ⟨L', ⟨fun a ha => hL.irrefl _ ((hms a).mpr ha),
      fun a b c ha hb hc => hL.trans _ _ _ ((hms a).mpr ha) ((hms b).mpr hb) ((hms c).mpr hc),
      fun a b ha hb hne => hL.total _ _ ((hms a).mpr ha) ((hms b).mpr hb)
        (fun h => hne (Ev.ofMust_injective h)),
      fun a b ha hb h => hL.hb _ _ ((hms a).mpr ha) ((hms b).mpr hb) ((hb_ofMust_iff a b).mpr h)⟩,
      (condB_ofMust_iff_of hso).mp hB, (condC_ofMust_iff_of hso).mp hC⟩
  · rintro ⟨L, hL, hB, hC⟩
    let L' : Ev Q → Ev Q → Prop := fun x y => ∃ a b, x = Ev.ofMust a ∧ y = Ev.ofMust b ∧ L a b
    have hL' : ∀ a b, L' (Ev.ofMust a) (Ev.ofMust b) ↔ L a b := fun a b =>
      ⟨fun ⟨a', b', h1, h2, h⟩ => by
        rw [Ev.ofMust_injective h1, Ev.ofMust_injective h2]; exact h,
       fun h => ⟨a, b, rfl, rfl, h⟩⟩
    have hso : ∀ a b, Graph.soMbox L' (Ev.ofMust a) (Ev.ofMust b) ↔ Must.Graph.soMbox L a b :=
      fun a b => and_congr Iff.rfl (and_congr Iff.rfl (hL' a b))
    have hpre : ∀ x, (Graph.ofMust G).MboxSend x → ∃ a, x = Ev.ofMust a ∧ G.MboxSend a :=
      fun x hx => by
        obtain ⟨a, ha, rfl⟩ := Graph.exists_of_mem_ofMust hx.1
        exact ⟨a, rfl, ha, hx.2⟩
    refine ⟨L', ⟨?_, ?_, ?_, ?_⟩, (condB_ofMust_iff_of hso).mpr hB, (condC_ofMust_iff_of hso).mpr hC⟩
    · intro x hx
      obtain ⟨a, rfl, ha⟩ := hpre x hx
      rw [hL']
      exact hL.irrefl a ha
    · intro x y z hx hy hz
      obtain ⟨a, rfl, ha⟩ := hpre x hx
      obtain ⟨b, rfl, hb⟩ := hpre y hy
      obtain ⟨c, rfl, hc⟩ := hpre z hz
      rw [hL', hL', hL']
      exact hL.trans a b c ha hb hc
    · intro x y hx hy hne
      obtain ⟨a, rfl, ha⟩ := hpre x hx
      obtain ⟨b, rfl, hb⟩ := hpre y hy
      rw [hL', hL']
      exact hL.total a b ha hb (fun h => hne (h ▸ rfl))
    · intro x y hx hy h
      obtain ⟨a, rfl, ha⟩ := hpre x hx
      obtain ⟨b, rfl, hb⟩ := hpre y hy
      rw [hL']
      exact hL.porf a b ha hb ((hb_ofMust_iff a b).mp h)

/-- **The bridge**: on an embedded Must graph, `ConsAll` is Must's `Model.comb` consistency. -/
theorem consAll_ofMust_iff_comb :
    (Graph.ofMust G).ConsAll ↔ (Must.Model.comb (Q := Q)).cons G := by
  change _ ↔ G.ConsOf (fun _ => True)
  have h := consMix_ofMust_iff (G := G)
  unfold Must.Graph.ConsOf at h ⊢
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    obtain ⟨hw, hp, hd, -⟩ := h.mp ⟨h0, h1, h2⟩
    exact ⟨hw, fun _ => hp (Or.inl rfl), fun _ => hd (Or.inr rfl), fun _ => mbox_ofMust_iff.mp h3⟩
  · rintro ⟨hw, hp, hd, hm⟩
    obtain ⟨h0, h1, h2⟩ := h.mpr ⟨hw, fun _ => hp trivial, fun _ => hd trivial,
      fun h' => by rcases h' with h' | h' <;> cases h'⟩
    exact ⟨h0, h1, h2, mbox_ofMust_iff.mpr (hm trivial)⟩

end Bridge

/-! ### Conservativity -/

/-- Without mailbox sends, `ConsAll` is `ConsMix`. -/
theorem consAll_iff_mix {G : Graph Q} (h : ∀ a ∈ G.events, ¬ a.SendOf .mbox) :
    G.ConsAll ↔ G.ConsMix :=
  ⟨fun hc => hc.mix, fun hc => ⟨hc.1, hc.2.1, hc.2.2, fun _ _ => False,
    ⟨fun a ha => absurd ha.2 (h a ha.1), fun a _ _ ha => absurd ha.2 (h a ha.1),
      fun a _ ha => absurd ha.2 (h a ha.1), fun a _ ha => absurd ha.2 (h a ha.1)⟩,
    fun _ _ _ _ _ _ hx => hx.1.2.2, fun _ _ _ _ _ _ _ _ hx => hx.2.2.1.2.2⟩⟩

/-- **Conservativity**: for a program without mailbox sends, the search of `Model.all` reaches
exactly the configurations of the search of `Model.mix`, for every selection. -/
theorem reachX_all_iff_mix (T : Sel Q) {P : Program Q} (hm : P.NoSendOf .mbox) {c : Config Q} :
    ReachX Model.all (tieOf Model.all T) P c ↔ ReachX Model.mix (tieOf Model.mix T) P c :=
  reachX_congr (fun a => ¬ a.SendOf .mbox) T (fun _ hH => consAll_iff_mix hH)
    (fun _ _ _ h => hm.not_nextEv h) (fun _ hE => hm.not_exec hE)

end Mixed.Pf
