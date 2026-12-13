import Mazurkiewicz.Induction.Forest

/-!
# The bounded forest for extensible models

`Induction/Forest.lean` proves, under SC, that an execution is a prefix of a
node of the tree of `P|κ` at every bounded budget above its count, and that a
cofinal set of bounded budgets is enough for safety. Here the same for every
extensible model.

* `exists_full_extension_of_extensible`: a consistent execution of a bounded
  program is a prefix of a full one (`exists_full_extension` is the case of
  SC; the proof is the same, with `Model.Extensible.cons_addMax`).
* `ExtClosedIn P M Bad`: `Bad` is closed under extension among the consistent
  executions of `P` under `M`; `extClosedIn_sc_iff` relates it to
  `ExtClosed`.
* `forest_cover_of_extensible`, `safe_iff_forest_cofinal_of_extensible`,
  `safe_iff_forest_uniform_of_extensible`.
-/

namespace Trust

open Program

variable {P : Program} {M : Model}

/-- `Bad` is closed under extension among the consistent executions of `P`
under `M`. For `M = SC` this is `ExtClosed P Bad`. -/
def ExtClosedIn (P : Program) (M : Model) (Bad : Set Graph) : Prop :=
  ∀ G G', GReach P M G → GReach P M G' → G ∈ Bad → G.IsPrefixOf G' → G' ∈ Bad

theorem extClosedIn_sc_iff {Bad : Set Graph} : ExtClosedIn P SC Bad ↔ ExtClosed P Bad := by
  constructor
  · intro h G G' hG hG' hb hp
    exact h G G' (greach_iff.mpr hG) (greach_iff.mpr hG') hb hp
  · intro h G G' hG hG' hb hp
    exact h G G' (greach_iff.mp hG) (greach_iff.mp hG') hb hp

/-- A consistent execution of a bounded program is a prefix of a full
consistent execution, for every extensible model (`exists_full_extension` is
the case of SC). -/
theorem exists_full_extension_of_extensible (hM : M.Extensible) {n : ℕ} (hn : P.Bounded n)
    {G : Graph} (hG : GReach P M G) :
    ∃ Gf, GReach P M Gf ∧ P.Full Gf ∧ G.IsPrefixOf Gf := by
  have key : ∀ k (G : Graph), G.Wf ∧ P.Exec G ∧ M.cons G →
      n * P.threads.length - G.events.card ≤ k →
      ∃ Gf, (Gf.Wf ∧ P.Exec Gf ∧ M.cons Gf) ∧ P.Full Gf ∧ G.IsPrefixOf Gf := by
    intro k
    induction k with
    | zero =>
      rintro G ⟨hG, hE, hc⟩ hk
      by_cases hf : P.Full G
      · exact ⟨G, ⟨hG, hE, hc⟩, hf, hG.isPrefixOf_refl⟩
      · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hf
        have hidx := idx_eq_of_mem_avail he
        have hcard : (G.addMax e).events.card = G.events.card + 1 := by
          rw [G.addMax_events, Finset.card_insert_of_notMem (not_mem_of_mem_avail hG he)]
        have h1 := (hE.addMax hG he).card_le (hG.addMax hidx) hn
        have h2 := hE.card_le hG hn
        omega
    | succ k ih =>
      rintro G ⟨hG, hE, hc⟩ hk
      by_cases hf : P.Full G
      · exact ⟨G, ⟨hG, hE, hc⟩, hf, hG.isPrefixOf_refl⟩
      · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hf
        have hidx := idx_eq_of_mem_avail he
        have hne := not_mem_of_mem_avail hG he
        have hcard : (G.addMax e).events.card = G.events.card + 1 := by
          rw [G.addMax_events, Finset.card_insert_of_notMem hne]
        obtain ⟨Gf, hGf, hff, hp⟩ := ih (G.addMax e)
          ⟨hG.addMax hidx, hE.addMax hG he, hM.cons_addMax hG hc hidx⟩ (by omega)
        exact ⟨Gf, hGf, hff, Graph.IsPrefixOf.trans (isPrefixOf_of_insert hG (hG.addMax hidx)
          hne (G.addMax_events e) (Graph.restrict_addMax hG hne).symm) hp⟩
  obtain ⟨Gf, hGf, hff, hp⟩ := key _ G (greach_iff.mp hG) (Nat.le_refl _)
  exact ⟨Gf, greach_iff.mpr hGf, hff, hp⟩

/-- Cover within a budget, for an extensible model: a consistent execution
`G` of `P` is a prefix of the graph of a node of the tree of `P|κ`, for every
bounded budget `κ` above `cnt(G)`. -/
theorem forest_cover_of_extensible (hM : M.Extensible) {G : Graph} (hG : GReach P M G)
    {κ : Tid → ℕ} {n : ℕ} (hn : ∀ t, κ t ≤ n) (hle : ∀ t, G.cnt t ≤ κ t) :
    ∃ c, Reach (P.trunc κ) M c ∧ G.IsPrefixOf c.abs := by
  obtain ⟨hw, hE, hc⟩ := greach_iff.mp hG
  have hb : (P.trunc κ).Bounded n := trunc_bounded hn
  have hG' : GReach (P.trunc κ) M G :=
    greach_iff.mpr ⟨hw, (exec_trunc_iff hw κ).mpr ⟨hE, hle⟩, hc⟩
  obtain ⟨Gf, hGf, hfull, hpre⟩ := exists_full_extension_of_extensible hM hb hG'
  obtain ⟨hwf, hEf, hcf⟩ := greach_iff.mp hGf
  obtain ⟨c, hr, habs⟩ := complete hb hM hwf hEf hcf hfull
  exact ⟨c, hr, habs ▸ hpre⟩

/-- For an extensible model and for `Bad` closed under extension, a set `K`
of bounded budgets is enough if every budget that is `0` outside the threads
of `P` is below a member of `K`. -/
theorem safe_iff_forest_cofinal_of_extensible (hM : M.Extensible) {Bad : Set Graph}
    (hext : ExtClosedIn P M Bad) {K : Set (Tid → ℕ)} (hbd : ∀ κ ∈ K, ∃ n, ∀ t, κ t ≤ n)
    (hcof : ∀ κ : Tid → ℕ, (∀ t, t ∉ P.threads → κ t = 0) → ∃ κ' ∈ K, ∀ t, κ t ≤ κ' t) :
    Safe P M Bad ↔ ∀ κ ∈ K, ∀ c, Reach (P.trunc κ) M c → c.abs ∉ Bad := by
  constructor
  · intro hs κ _ c hr
    exact hs.reach_trunc hr
  · intro h G hG hbad
    obtain ⟨hw, hE, hc⟩ := greach_iff.mp hG
    obtain ⟨κ, hκ, hle⟩ := hcof G.cnt (fun t ht => hE.cnt_of_not_mem hw ht)
    obtain ⟨n, hn⟩ := hbd κ hκ
    obtain ⟨c, hr, hpre⟩ := forest_cover_of_extensible hM hG hn hle
    obtain ⟨hwc, hEc, hcc, -⟩ := hr.trunc_sound
    exact h κ hκ c hr (hext G c.abs hG (greach_iff.mpr ⟨hwc, hEc, hcc⟩) hbad hpre)

/-- For an extensible model and for `Bad` closed under extension, the constant
budgets are enough. -/
theorem safe_iff_forest_uniform_of_extensible (hM : M.Extensible) {Bad : Set Graph}
    (hext : ExtClosedIn P M Bad) :
    Safe P M Bad ↔ ∀ (n : ℕ) (c : Config), Reach (P.trunc (fun _ => n)) M c → c.abs ∉ Bad := by
  have h := safe_iff_forest_cofinal_of_extensible (P := P) hM hext
    (K := Set.range (fun (n : ℕ) (_ : Tid) => n))
    (by rintro _ ⟨n, rfl⟩; exact ⟨n, fun _ => le_refl _⟩)
    (fun κ h0 => ⟨fun _ => (P.threads.map κ).sum, ⟨_, rfl⟩, fun t => by
      by_cases ht : t ∈ P.threads
      · exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ht)
      · rw [h0 t ht]; exact Nat.zero_le _⟩)
  rw [h]
  constructor
  · intro h' n c hr
    exact h' _ ⟨n, rfl⟩ c hr
  · rintro h' _ ⟨n, rfl⟩ c hr
    exact h' n c hr

end Trust
