import Mazurkiewicz.Mixed.Proof.Graph

/-!
# Mixed M1: operations on graphs

Mirrors `Must/Ops.lean`, `Must/OpsMore.lean`, `Must/Compute.lean` (`Supp`) with the memory
components; the coherence operations are Trust's (`Lib/ListOrder.lean`: `List.Before`,
`List.insertAfter`, reused unchanged).

* `restrict E`: Must's, and `co x` filtered to `E`.
* `add e src msrc out`: Must's `add`, a memory source `msrc`, and a write placed **co-last**
  (`co x ++ [e]`): this is the canonical (maximal) placement (the one `ext_write` and the revisit guard graph use).
* `addAt e wp`: a write placed immediately `co`-after `wp` (`init`: first; `w p`:
  `insertAfter p`); the non-revisit write steps and the final placement of a revisiting write.
* `setRF r x` (Must's), `setMRF r m`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation

namespace Graph

variable {Q : Type} [DecidableEq Q] (G : Graph Q)

/-! ### Definitions -/

/-- The restriction `G|E`. -/
def restrict (E : Finset (Ev Q)) : Graph Q where
  events := G.events ∩ E
  rf := fun e => if e ∈ E then G.rf e else none
  mrf := fun e => if e ∈ E then G.mrf e else none
  nd := fun e => if e ∈ E then G.nd e else none
  co := fun x => (G.co x).filter (fun e => decide (e ∈ E))

/-- The removal `G \ S`. -/
def remove (S : Finset (Ev Q)) : Graph Q := G.restrict (G.events \ S)

/-- Add `e` with message source `src`, memory source `msrc`, outcome `out`; a write is placed
`co`-last. -/
def add (e : Ev Q) (src : Option (Src Q)) (msrc : Option (MSrc Q)) (out : Option Val) :
    Graph Q where
  events := insert e G.events
  rf := Function.update G.rf e src
  mrf := Function.update G.mrf e msrc
  nd := Function.update G.nd e out
  co := fun x => if e.IsWriteOf x then G.co x ++ [e] else G.co x

/-- The coherence list with `e` placed immediately after `wp`. -/
def placeAfter (l : List (Ev Q)) (e : Ev Q) : MSrc Q → List (Ev Q)
  | .init => e :: l
  | .w p => l.insertAfter p e

/-- Add the write `e` immediately `co`-after `wp`. -/
def addAt (e : Ev Q) (wp : MSrc Q) : Graph Q where
  events := insert e G.events
  rf := Function.update G.rf e none
  mrf := Function.update G.mrf e none
  nd := Function.update G.nd e none
  co := fun x => if e.IsWriteOf x then placeAfter (G.co x) e wp else G.co x

/-- Change the message source of `r` (Must's `SetRF`). -/
def setRF (r : Ev Q) (x : Src Q) : Graph Q := { G with rf := Function.update G.rf r (some x) }

/-- Change the memory source of `r`. -/
def setMRF (r : Ev Q) (m : MSrc Q) : Graph Q := { G with mrf := Function.update G.mrf r (some m) }

/-- `G'` is a prefix of `G` (Must's `IsPrefixOf`). -/
def IsPrefixOf (G' G : Graph Q) : Prop := ∃ E, G.Closed E ∧ G' = G.restrict E

@[simp] theorem restrict_events (E : Finset (Ev Q)) : (G.restrict E).events = G.events ∩ E := rfl
@[simp] theorem restrict_rf (E : Finset (Ev Q)) (e : Ev Q) :
    (G.restrict E).rf e = if e ∈ E then G.rf e else none := rfl
@[simp] theorem restrict_mrf (E : Finset (Ev Q)) (e : Ev Q) :
    (G.restrict E).mrf e = if e ∈ E then G.mrf e else none := rfl
@[simp] theorem restrict_nd (E : Finset (Ev Q)) (e : Ev Q) :
    (G.restrict E).nd e = if e ∈ E then G.nd e else none := rfl
@[simp] theorem restrict_co (E : Finset (Ev Q)) (x : Loc) :
    (G.restrict E).co x = (G.co x).filter (fun e => decide (e ∈ E)) := rfl
@[simp] theorem add_events (e : Ev Q) src msrc out :
    (G.add e src msrc out).events = insert e G.events := rfl
@[simp] theorem add_rf (e : Ev Q) src msrc out :
    (G.add e src msrc out).rf = Function.update G.rf e src := rfl
@[simp] theorem add_mrf (e : Ev Q) src msrc out :
    (G.add e src msrc out).mrf = Function.update G.mrf e msrc := rfl
@[simp] theorem add_nd (e : Ev Q) src msrc out :
    (G.add e src msrc out).nd = Function.update G.nd e out := rfl
theorem add_co (e : Ev Q) src msrc out (x : Loc) :
    (G.add e src msrc out).co x = if e.IsWriteOf x then G.co x ++ [e] else G.co x := rfl

variable {G}

theorem restrict_rf_eq_some {E : Finset (Ev Q)} {e : Ev Q} {x : Src Q}
    (h : (G.restrict E).rf e = some x) : G.rf e = some x ∧ e ∈ E := by
  by_cases he : e ∈ E
  · simp only [restrict_rf, he, ↓reduceIte] at h; exact ⟨h, he⟩
  · simp only [restrict_rf, he, ↓reduceIte] at h; cases h

theorem restrict_mrf_eq_some {E : Finset (Ev Q)} {e : Ev Q} {x : MSrc Q}
    (h : (G.restrict E).mrf e = some x) : G.mrf e = some x ∧ e ∈ E := by
  by_cases he : e ∈ E
  · simp only [restrict_mrf, he, ↓reduceIte] at h; exact ⟨h, he⟩
  · simp only [restrict_mrf, he, ↓reduceIte] at h; cases h

theorem restrict_nd_eq_some {E : Finset (Ev Q)} {e : Ev Q} {v : Val}
    (h : (G.restrict E).nd e = some v) : G.nd e = some v ∧ e ∈ E := by
  by_cases he : e ∈ E
  · simp only [restrict_nd, he, ↓reduceIte] at h; exact ⟨h, he⟩
  · simp only [restrict_nd, he, ↓reduceIte] at h; cases h

theorem before_restrict {E : Finset (Ev Q)} {x : Loc} {a b : Ev Q} :
    ((G.restrict E).co x).Before a b ↔ (G.co x).Before a b ∧ a ∈ E ∧ b ∈ E := by
  rw [restrict_co, List.before_filter_iff]
  simp

/-! ### Restriction: causality and happens-before -/

theorem porfStep_restrict_le (E : Finset (Ev Q)) {a b : Ev Q}
    (h : (G.restrict E).porfStep a b) : G.porfStep a b := by
  rcases h with ⟨ha, hb, ht, hi⟩ | ⟨hb, hrf⟩ | ⟨hb, hm⟩
  · exact Or.inl ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp hb).1, ht, hi⟩
  · exact Or.inr (Or.inl ⟨(Finset.mem_inter.mp hb).1, (restrict_rf_eq_some hrf).1⟩)
  · exact Or.inr (Or.inr ⟨(Finset.mem_inter.mp hb).1, (restrict_mrf_eq_some hm).1⟩)

theorem porf_restrict_le (E : Finset (Ev Q)) {a b : Ev Q} (h : (G.restrict E).porf a b) :
    G.porf a b :=
  TransGen.mono (fun _ _ => porfStep_restrict_le E) a b h

/-- A happens-before step of a restriction is a step of the graph (SC: restriction keeps
consistency). -/
theorem hbStep_restrict_le (E : Finset (Ev Q)) {a b : Ev Q}
    (h : (G.restrict E).hbStep a b) : G.hbStep a b := by
  rcases h with h | ⟨x, h⟩ | ⟨x, hr, hrx, hw, hsrc⟩
  · exact Or.inl (porfStep_restrict_le E h)
  · exact Or.inr (Or.inl ⟨x, (before_restrict.mp h).1⟩)
  · have hrE := (Finset.mem_inter.mp hr).2
    refine Or.inr (Or.inr ⟨x, (Finset.mem_inter.mp hr).1, hrx,
      (List.mem_filter.mp hw).1, ?_⟩)
    simp only [restrict_mrf, hrE, ↓reduceIte] at hsrc
    rcases hsrc with h | ⟨w₀, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨w₀, h1, (before_restrict.mp h2).1⟩

theorem hb_restrict_le (E : Finset (Ev Q)) {a b : Ev Q} (h : (G.restrict E).hb a b) :
    G.hb a b :=
  TransGen.mono (fun _ _ => hbStep_restrict_le E) a b h

/-- On a closed set, the causality steps of the restriction are the restricted steps. -/
theorem porfStep_restrict_eq {E : Finset (Ev Q)} (hE : G.Closed E) :
    (G.restrict E).porfStep = Maz.Restrict G.porfStep (↑(G.events ∩ E) : Set (Ev Q)) := by
  funext a b
  apply propext
  constructor
  · intro h
    have h' := porfStep_restrict_le E h
    have hb : b ∈ G.events ∩ E := by
      rcases h with ⟨-, hb, -⟩ | ⟨hb, -⟩ | ⟨hb, -⟩ <;> exact hb
    exact ⟨h', hE h' (Finset.mem_coe.mpr hb), Finset.mem_coe.mpr hb⟩
  · rintro ⟨h, ha, hb⟩
    have ha := Finset.mem_coe.mp ha
    have hb := Finset.mem_coe.mp hb
    rcases h with ⟨-, -, ht, hi⟩ | ⟨-, hrf⟩ | ⟨-, hm⟩
    · exact Or.inl ⟨ha, hb, ht, hi⟩
    · refine Or.inr (Or.inl ⟨hb, ?_⟩)
      simp only [restrict_rf, (Finset.mem_inter.mp hb).2, ↓reduceIte]
      exact hrf
    · refine Or.inr (Or.inr ⟨hb, ?_⟩)
      simp only [restrict_mrf, (Finset.mem_inter.mp hb).2, ↓reduceIte]
      exact hm

/-- `porf` of a restriction to a closed set is the restriction of `porf`. -/
theorem porf_restrict_iff {E : Finset (Ev Q)} (hE : G.Closed E) {a b : Ev Q}
    (hb : b ∈ G.events ∩ E) : (G.restrict E).porf a b ↔ G.porf a b := by
  unfold porf
  rw [porfStep_restrict_eq hE]
  exact Maz.transGen_restrict_iff hE (Finset.mem_coe.mpr hb)

/-! ### Support -/

theorem Supp.restrict (hG : G.Supp) (E : Finset (Ev Q)) : (G.restrict E).Supp := by
  refine ⟨fun e he => ?_, fun x e he => ?_⟩
  · rw [restrict_events, Finset.mem_inter, not_and_or] at he
    by_cases hE : e ∈ E
    · have hG' := hG.1 e (he.resolve_right (not_not.mpr hE))
      simp [hE, hG'.1, hG'.2.1, hG'.2.2]
    · simp [hE]
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp he
    exact Finset.mem_inter.mpr ⟨hG.2 x e h1, of_decide_eq_true h2⟩

/-- Two restrictions of a graph with `Supp` to sets with the same events of the graph are
equal (Must's `Supp.restrict_congr`). -/
theorem Supp.restrict_congr (hG : G.Supp) {E E' : Finset (Ev Q)}
    (h : ∀ x ∈ G.events, x ∈ E ↔ x ∈ E') : G.restrict E = G.restrict E' := by
  have hn : ∀ e, e ∉ G.events → G.rf e = none ∧ G.mrf e = none ∧ G.nd e = none := hG.1
  apply Graph.ext
  · ext x
    simp only [restrict_events, Finset.mem_inter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (h x h1).mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, (h x h1).mpr h2⟩⟩
  · funext e
    by_cases he : e ∈ G.events
    · simp [restrict_rf, (h e he)]
    · simp [restrict_rf, (hn e he).1]
  · funext e
    by_cases he : e ∈ G.events
    · simp [restrict_mrf, (h e he)]
    · simp [restrict_mrf, (hn e he).2.1]
  · funext e
    by_cases he : e ∈ G.events
    · simp [restrict_nd, (h e he)]
    · simp [restrict_nd, (hn e he).2.2]
  · funext x
    simp only [restrict_co]
    exact List.filter_congr fun e he => by simp [h e (hG.2 x e he)]

theorem restrict_restrict (G : Graph Q) (E E' : Finset (Ev Q)) :
    (G.restrict E).restrict E' = G.restrict (E ∩ E') := by
  apply Graph.ext
  · simp [Finset.inter_assoc]
  · funext e; by_cases h1 : e ∈ E <;> by_cases h2 : e ∈ E' <;> simp [h1, h2]
  · funext e; by_cases h1 : e ∈ E <;> by_cases h2 : e ∈ E' <;> simp [h1, h2]
  · funext e; by_cases h1 : e ∈ E <;> by_cases h2 : e ∈ E' <;> simp [h1, h2]
  · funext x
    simp only [restrict_co, List.filter_filter]
    exact List.filter_congr fun e _ => by simp [Finset.mem_inter, Bool.and_comm]

/-! ### Restriction: well-formedness -/

variable [Membership Val Q]

/-- Restriction to a set closed under `po`-predecessors that keeps the message and memory
source of every kept event is well-formed (Must's `Wf.restrict_of`). -/
theorem Wf.restrict_of (hG : G.Wf) {E : Finset (Ev Q)}
    (hpo : ∀ a b, G.po a b → b ∈ E → a ∈ E)
    (hrf : ∀ r ∈ G.events ∩ E, ∀ s, G.rf r = some (.snd s) → s ∈ E)
    (hmrf : ∀ r ∈ G.events ∩ E, ∀ w, G.mrf r = some (.w w) → w ∈ E) :
    (G.restrict E).Wf := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e1 h1 e2 h2
    exact hG.idx_inj e1 (Finset.mem_inter.mp h1).1 e2 (Finset.mem_inter.mp h2).1
  · intro e1 h1 i hi
    obtain ⟨h1G, h1E⟩ := Finset.mem_inter.mp h1
    obtain ⟨e', he', ht, hi'⟩ := hG.idx_contig e1 h1G i hi
    exact ⟨e', Finset.mem_inter.mpr ⟨he', hpo e' e1 ⟨he', h1G, ht, by omega⟩ h1E⟩, ht, hi'⟩
  · intro e1
    rw [restrict_rf, restrict_events, Finset.mem_inter]
    by_cases h : e1 ∈ E
    · simp [h, hG.rf_isSome]
    · simp [h]
  · intro r1 h1
    exact hG.rf_bot r1 (restrict_rf_eq_some h1).1
  · intro r1 s h1
    obtain ⟨h1, hE⟩ := restrict_rf_eq_some h1
    exact Finset.mem_inter.mpr ⟨hG.rf_mem _ _ h1,
      hrf r1 (Finset.mem_inter.mpr ⟨(hG.rf_some h1).1, hE⟩) s h1⟩
  · intro r1 r2 s h1 h2
    exact hG.rf_once _ _ _ (restrict_rf_eq_some h1).1 (restrict_rf_eq_some h2).1
  · intro r1 s h1
    exact hG.rf_match _ _ (restrict_rf_eq_some h1).1
  · intro e1
    rw [restrict_mrf, restrict_events, Finset.mem_inter]
    by_cases h : e1 ∈ E
    · simp [h, hG.mrf_isSome]
    · simp [h]
  · intro r1 w h1
    obtain ⟨h1, hE⟩ := restrict_mrf_eq_some h1
    obtain ⟨hw, hx⟩ := hG.mrf_mem _ _ h1
    exact ⟨Finset.mem_inter.mpr ⟨hw,
      hmrf r1 (Finset.mem_inter.mpr ⟨(hG.mrf_some h1).1, hE⟩) w h1⟩, hx⟩
  · intro e1
    rw [restrict_nd, restrict_events, Finset.mem_inter]
    by_cases h : e1 ∈ E
    · simp [h, hG.nd_isSome]
    · simp [h]
  · intro e1 v h1
    exact hG.nd_mem e1 v (restrict_nd_eq_some h1).1
  · intro x e
    rw [restrict_co, List.mem_filter, hG.co_mem, restrict_events, Finset.mem_inter]
    simp only [decide_eq_true_eq]
    tauto
  · intro x
    exact (hG.co_nodup x).filter _
  · intro a h
    exact hG.porf_irrefl a (porf_restrict_le E h)

/-- Restriction to a `porf`-closed set is well-formed. -/
theorem Wf.restrict (hG : G.Wf) {E : Finset (Ev Q)} (hE : G.Closed E) : (G.restrict E).Wf := by
  refine hG.restrict_of (fun a b hab hb => ?_) (fun r hr s hs => ?_) (fun r hr w hw => ?_)
  · have hb' : b ∈ G.events ∩ E := Finset.mem_inter.mpr ⟨hab.2.1, hb⟩
    exact (Finset.mem_inter.mp (hE (Or.inl hab) (Finset.mem_coe.mpr hb'))).2
  · exact (Finset.mem_inter.mp (hE (Or.inr (Or.inl ⟨(Finset.mem_inter.mp hr).1, hs⟩))
      (Finset.mem_coe.mpr hr))).2
  · exact (Finset.mem_inter.mp (hE (Or.inr (Or.inr ⟨(Finset.mem_inter.mp hr).1, hw⟩))
      (Finset.mem_coe.mpr hr))).2

theorem Wf.restrict_self (hG : G.Wf) : G.restrict G.events = G := by
  apply Graph.ext
  · simp
  · funext e; by_cases h : e ∈ G.events
    · simp [h]
    · simp [h, hG.rf_none (Or.inl h)]
  · funext e; by_cases h : e ∈ G.events
    · simp [h]
    · simp [h, hG.mrf_none (Or.inl h)]
  · funext e; by_cases h : e ∈ G.events
    · simp [h]
    · simp [h, hG.nd_none (Or.inl h)]
  · funext x
    simp only [restrict_co]
    exact List.filter_eq_self.mpr fun e he => by simp [hG.co_sub he]

/-! ### Additions -/

variable {e : Ev Q} {src : Option (Src Q)} {msrc : Option (MSrc Q)} {out : Option Val}

theorem Wf.porfStep_add_cases (hG : G.Wf) (hidx : e.idx = G.cnt e.tid) {a b : Ev Q}
    (h : (G.add e src msrc out).porfStep a b) : G.porfStep a b ∨ b = e := by
  rcases h with ⟨ha, hb, ht, hi⟩ | ⟨hb, hrf⟩ | ⟨hb, hm⟩
  · rw [add_events, Finset.mem_insert] at ha hb
    rcases hb with hb | hb
    · exact Or.inr hb
    · rcases ha with ha | ha
      · subst ha
        have := hG.idx_lt_of_idx_eq_cnt hidx hb ht.symm
        omega
      · exact Or.inl (Or.inl ⟨ha, hb, ht, hi⟩)
  · by_cases h : b = e
    · exact Or.inr h
    · rw [add_events, Finset.mem_insert] at hb
      rw [add_rf, Function.update_of_ne h] at hrf
      exact Or.inl (Or.inr (Or.inl ⟨hb.resolve_left h, hrf⟩))
  · by_cases h : b = e
    · exact Or.inr h
    · rw [add_events, Finset.mem_insert] at hb
      rw [add_mrf, Function.update_of_ne h] at hm
      exact Or.inl (Or.inr (Or.inr ⟨hb.resolve_left h, hm⟩))

theorem Wf.not_porfStep_add_left (hG : G.Wf) (hidx : e.idx = G.cnt e.tid)
    (hsrc : ∀ s, src = some (.snd s) → s ∈ G.events)
    (hmsrc : ∀ w, msrc = some (.w w) → w ∈ G.events) (b : Ev Q) :
    ¬ (G.add e src msrc out).porfStep e b := by
  have he := hG.not_mem_of_idx_eq_cnt hidx
  rintro (⟨-, hb, ht, hi⟩ | ⟨hb, hrf⟩ | ⟨hb, hm⟩)
  · rw [add_events, Finset.mem_insert] at hb
    rcases hb with hb | hb
    · subst hb; omega
    · have := hG.idx_lt_of_idx_eq_cnt hidx hb ht.symm
      omega
  · by_cases h : b = e
    · rw [h, add_rf, Function.update_self] at hrf
      exact he (hsrc e hrf)
    · rw [add_rf, Function.update_of_ne h] at hrf
      exact he (hG.rf_mem _ _ hrf)
  · by_cases h : b = e
    · rw [h, add_mrf, Function.update_self] at hm
      exact he (hmsrc e hm)
    · rw [add_mrf, Function.update_of_ne h] at hm
      exact he (hG.mrf_mem _ _ hm).1

theorem Wf.porfStep_add_of_porfStep (hG : G.Wf) (hidx : e.idx = G.cnt e.tid) {a b : Ev Q}
    (h : G.porfStep a b) : (G.add e src msrc out).porfStep a b := by
  have he := hG.not_mem_of_idx_eq_cnt hidx
  rcases h with ⟨ha, hb, ht, hi⟩ | ⟨hb, hrf⟩ | ⟨hb, hm⟩
  · exact Or.inl ⟨Finset.mem_insert_of_mem ha, Finset.mem_insert_of_mem hb, ht, hi⟩
  · have hne : b ≠ e := fun h => he (h ▸ hb)
    exact Or.inr (Or.inl ⟨Finset.mem_insert_of_mem hb,
      by rw [add_rf, Function.update_of_ne hne]; exact hrf⟩)
  · have hne : b ≠ e := fun h => he (h ▸ hb)
    exact Or.inr (Or.inr ⟨Finset.mem_insert_of_mem hb,
      by rw [add_mrf, Function.update_of_ne hne]; exact hm⟩)

/-- `porf` of an addition between old events is `porf` of the graph. -/
theorem Wf.porf_add_iff (hG : G.Wf) (hidx : e.idx = G.cnt e.tid)
    (hsrc : ∀ s, src = some (.snd s) → s ∈ G.events)
    (hmsrc : ∀ w, msrc = some (.w w) → w ∈ G.events) {a b : Ev Q} (hb : b ≠ e) :
    (G.add e src msrc out).porf a b ↔ G.porf a b := by
  constructor
  · intro h
    exact (Maz.transGen_of_sink (r' := (G.add e src msrc out).porfStep) (e := e)
      (fun _ _ => hG.porfStep_add_cases hidx)
      (hG.not_porfStep_add_left hidx hsrc hmsrc) h).resolve_right hb
  · exact TransGen.mono (fun _ _ => hG.porfStep_add_of_porfStep hidx) a b

/-- Adding the next event of a thread keeps the graph well-formed when its sources and outcome
fit its label (Must's `Wf.add` with the memory clauses). -/
theorem Wf.add (hG : G.Wf) (hidx : e.idx = G.cnt e.tid)
    (hsrc : src.isSome ↔ e.IsRecv)
    (hbot : src = some .bot → e.IsRecvNB)
    (hsnd : ∀ s, src = some (.snd s) → s ∈ G.US ∧ s.Matches e)
    (hmsrc : msrc.isSome ↔ e.IsRead)
    (hw : ∀ w, msrc = some (.w w) → w ∈ G.events ∧ ∃ x, e.IsReadOf x ∧ w.IsWriteOf x)
    (hout : out.isSome ↔ e.IsND)
    (hval : ∀ v, out = some v → v ∈ e.ndSet) :
    (G.add e src msrc out).Wf := by
  have he : e ∉ G.events := hG.not_mem_of_idx_eq_cnt hidx
  have hsrcG : ∀ s, src = some (.snd s) → s ∈ G.events :=
    fun s hs => ((G.mem_US).mp (hsnd s hs).1).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e1 h1 e2 h2 ht hi
    rw [add_events, Finset.mem_insert] at h1 h2
    rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
    · rfl
    · have := hG.idx_lt_of_idx_eq_cnt hidx h2 ht.symm; omega
    · have := hG.idx_lt_of_idx_eq_cnt hidx h1 ht; omega
    · exact hG.idx_inj _ h1 _ h2 ht hi
  · intro e1 h1 i hi
    rw [add_events, Finset.mem_insert] at h1
    rcases h1 with rfl | h1
    · rw [hidx] at hi
      obtain ⟨e', he', ht, hi'⟩ := (hG.exists_idx_iff _ _).mpr hi
      exact ⟨e', Finset.mem_insert_of_mem he', ht, hi'⟩
    · obtain ⟨e', he', ht, hi'⟩ := hG.idx_contig e1 h1 i hi
      exact ⟨e', Finset.mem_insert_of_mem he', ht, hi'⟩
  · intro e1
    by_cases h : e1 = e
    · subst h; simp [hsrc]
    · rw [add_rf, Function.update_of_ne h, hG.rf_isSome, add_events, Finset.mem_insert]
      simp [h]
  · intro r1 h1
    by_cases h : r1 = e
    · rw [h, add_rf, Function.update_self] at h1
      rw [h]; exact hbot h1
    · rw [add_rf, Function.update_of_ne h] at h1
      exact hG.rf_bot r1 h1
  · intro r1 s h1
    by_cases h : r1 = e
    · rw [h, add_rf, Function.update_self] at h1
      exact Finset.mem_insert_of_mem (hsrcG s h1)
    · rw [add_rf, Function.update_of_ne h] at h1
      exact Finset.mem_insert_of_mem (hG.rf_mem _ _ h1)
  · intro r1 r2 s h1 h2
    have key : ∀ r', r' ≠ e → G.rf r' = some (.snd s) → src = some (.snd s) → False :=
      fun r' _ h' hs => ((G.mem_US).mp (hsnd s hs).1).2.2 r' (hG.rf_some h').1 h'
    by_cases ha : r1 = e <;> by_cases hb : r2 = e
    · rw [ha, hb]
    · rw [ha, add_rf, Function.update_self] at h1
      rw [add_rf, Function.update_of_ne hb] at h2
      exact (key r2 hb h2 h1).elim
    · rw [hb, add_rf, Function.update_self] at h2
      rw [add_rf, Function.update_of_ne ha] at h1
      exact (key r1 ha h1 h2).elim
    · rw [add_rf, Function.update_of_ne ha] at h1
      rw [add_rf, Function.update_of_ne hb] at h2
      exact hG.rf_once _ _ _ h1 h2
  · intro r1 s h1
    by_cases h : r1 = e
    · rw [h, add_rf, Function.update_self] at h1
      rw [h]; exact (hsnd s h1).2
    · rw [add_rf, Function.update_of_ne h] at h1
      exact hG.rf_match _ _ h1
  · intro e1
    by_cases h : e1 = e
    · subst h; simp [hmsrc]
    · rw [add_mrf, Function.update_of_ne h, hG.mrf_isSome, add_events, Finset.mem_insert]
      simp [h]
  · intro r1 w h1
    by_cases h : r1 = e
    · rw [h, add_mrf, Function.update_self] at h1
      obtain ⟨hw1, hw2⟩ := hw w h1
      exact ⟨Finset.mem_insert_of_mem hw1, h ▸ hw2⟩
    · rw [add_mrf, Function.update_of_ne h] at h1
      obtain ⟨hw1, hw2⟩ := hG.mrf_mem _ _ h1
      exact ⟨Finset.mem_insert_of_mem hw1, hw2⟩
  · intro e1
    by_cases h : e1 = e
    · subst h; simp [hout]
    · rw [add_nd, Function.update_of_ne h, hG.nd_isSome, add_events, Finset.mem_insert]
      simp [h]
  · intro e1 v h1
    by_cases h : e1 = e
    · rw [h, add_nd, Function.update_self] at h1
      rw [h]; exact hval v h1
    · rw [add_nd, Function.update_of_ne h] at h1
      exact hG.nd_mem e1 v h1
  · intro x e1
    rw [add_co, add_events, Finset.mem_insert]
    split_ifs with hx
    · rw [List.mem_append, List.mem_singleton, hG.co_mem]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨Or.inr h1, h2⟩
        · exact ⟨Or.inl rfl, hx⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inr rfl
        · exact Or.inl ⟨h1, h2⟩
    · rw [hG.co_mem]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd h2 hx
        · exact ⟨h1, h2⟩
  · intro x
    rw [add_co]
    split_ifs
    · exact List.nodup_append.mpr ⟨hG.co_nodup x, List.nodup_singleton e,
        fun a ha b hb => by
          rw [List.mem_singleton] at hb
          subst hb
          exact fun h => he (h ▸ hG.co_sub ha)⟩
    · exact hG.co_nodup x
  · exact Maz.Acyclic.of_sink hG.porf_irrefl (fun _ _ => hG.porfStep_add_cases hidx)
      (hG.not_porfStep_add_left hidx hsrcG fun w h => (hw w h).1)

/-- Removing the event just added gives back the graph. -/
theorem Wf.remove_add (hG : G.Wf) (hidx : e.idx = G.cnt e.tid) :
    (G.add e src msrc out).remove {e} = G := by
  have he := hG.not_mem_of_idx_eq_cnt hidx
  have hset : ∀ q, q ∈ insert e G.events \ {e} ↔ q ∈ G.events := by
    intro q
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, hne⟩
      · exact absurd h hne
      · exact h
    · intro h
      exact ⟨Or.inr h, fun hq => he (hq ▸ h)⟩
  apply Graph.ext
  · ext q
    simp only [remove, restrict_events, add_events, Finset.mem_inter, hset]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_insert_of_mem h, h⟩⟩
  · funext q
    simp only [remove, restrict_rf, add_events, hset, add_rf]
    split_ifs with hq
    · exact Function.update_of_ne (fun h : q = e => he (h ▸ hq)) _ _
    · exact (hG.rf_none (Or.inl hq)).symm
  · funext q
    simp only [remove, restrict_mrf, add_events, hset, add_mrf]
    split_ifs with hq
    · exact Function.update_of_ne (fun h : q = e => he (h ▸ hq)) _ _
    · exact (hG.mrf_none (Or.inl hq)).symm
  · funext q
    simp only [remove, restrict_nd, add_events, hset, add_nd]
    split_ifs with hq
    · exact Function.update_of_ne (fun h : q = e => he (h ▸ hq)) _ _
    · exact (hG.nd_none (Or.inl hq)).symm
  · funext x
    simp only [remove, restrict_co, add_events, hset, add_co]
    have hco : (G.co x).filter (fun q => decide (q ∈ G.events)) = G.co x :=
      List.filter_eq_self.mpr fun q hq => by simp [hG.co_sub hq]
    split_ifs
    · rw [List.filter_append, hco]
      simp [he]
    · exact hco

end Graph

end Mixed.Pf
