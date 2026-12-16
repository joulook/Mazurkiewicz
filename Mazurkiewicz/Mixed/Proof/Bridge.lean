import Mazurkiewicz.Mixed.Proof.Model

/-!
# Mixed M1: the bridge to Must

A Must graph is a mixed graph with message labels only, no memory reads-from and empty
coherence (`Graph.ofMust`). On such graphs:

* `porfStep`, `porf`, `hbStep` of the mixed graph are Must's `porfStep`/`porf` on the preimages
  (`porfStep_ofMust_iff`, `porf_ofMust_iff`, `hbStep_ofMust_iff`);
* well-formedness coincides (`wf_ofMust_iff`), and SC consistency of the mixed graph is Must's
  well-formedness (`consSC_ofMust_iff`): with no memory events `hb = porf`, whose acyclicity is
  Must's `porf_irrefl`.

No Trust bridge: Trust's `TEv` is a different event type with `Trust.Graph.init` in the graph;
that bridge is in `TrustBridge.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation

variable {Q : Type} [DecidableEq Q]

/-- Must's sources as mixed sources. -/
def Src.ofMust : Must.Src Q → Src Q
  | .bot => .bot
  | .snd s => .snd (Ev.ofMust s)

theorem Src.ofMust_injective : Function.Injective (Src.ofMust (Q := Q)) := by
  intro a b h
  cases a <;> cases b <;> simp only [Src.ofMust, reduceCtorEq, Src.snd.injEq] at h
  · rfl
  · rw [Ev.ofMust_injective h]

namespace Ev

/-- A mixed event is a Must event or carries a memory label. -/
theorem ofMust_or_mem (e : Ev Q) : (∃ e', e = ofMust e') ∨ ∃ a, e.lab = .mem a := by
  obtain ⟨t, i, l⟩ := e
  cases l with
  | msg l => exact Or.inl ⟨⟨t, i, l⟩, rfl⟩
  | mem a => exact Or.inr ⟨a, rfl⟩

theorem toMust?_of_mem {e : Ev Q} {a : Trust.Act} (h : e.lab = .mem a) : e.toMust? = none := by
  simp [toMust?, h, Lab.toMust?]

theorem not_isRecv_of_mem {e : Ev Q} {a : Trust.Act} (h : e.lab = .mem a) : ¬ e.IsRecv := by
  simp [IsRecv, h, Lab.LiftM]

theorem not_isND_of_mem {e : Ev Q} {a : Trust.Act} (h : e.lab = .mem a) : ¬ e.IsND := by
  simp [IsND, h, Lab.LiftM]

theorem not_isWriteOf_ofMust (e : Must.Ev Q) (x : Loc) : ¬ (ofMust e).IsWriteOf x :=
  fun h => not_isWrite_ofMust e h.isWrite

end Ev

namespace Graph

/-- A Must graph as a mixed graph: message events, no memory sources, empty coherence. -/
def ofMust (G : Must.Graph Q) : Graph Q where
  events := G.events.map ⟨Ev.ofMust, Ev.ofMust_injective⟩
  rf := fun e => match e.toMust? with
    | some e' => (G.rf e').map Src.ofMust
    | none => none
  mrf := fun _ => none
  nd := fun e => match e.toMust? with
    | some e' => G.nd e'
    | none => none
  co := fun _ => []

variable {G : Must.Graph Q}

@[simp] theorem ofMust_rf (e : Must.Ev Q) : (ofMust G).rf (Ev.ofMust e) = (G.rf e).map Src.ofMust := by
  simp [ofMust]

@[simp] theorem ofMust_nd (e : Must.Ev Q) : (ofMust G).nd (Ev.ofMust e) = G.nd e := by
  simp [ofMust]

@[simp] theorem ofMust_mrf (e : Ev Q) : (ofMust G).mrf e = none := rfl

@[simp] theorem ofMust_co (x : Loc) : (ofMust G).co x = [] := rfl

theorem ofMust_rf_mem {e : Ev Q} {a : Trust.Act} (h : e.lab = .mem a) : (ofMust G).rf e = none := by
  simp [ofMust, Ev.toMust?_of_mem h]

theorem ofMust_nd_mem {e : Ev Q} {a : Trust.Act} (h : e.lab = .mem a) : (ofMust G).nd e = none := by
  simp [ofMust, Ev.toMust?_of_mem h]

@[simp] theorem mem_ofMust_events (e : Must.Ev Q) : Ev.ofMust e ∈ (ofMust G).events ↔ e ∈ G.events := by
  simp [ofMust]

theorem exists_of_mem_ofMust {x : Ev Q} (h : x ∈ (ofMust G).events) : ∃ e ∈ G.events, x = Ev.ofMust e := by
  simp only [ofMust, Finset.mem_map, Function.Embedding.coeFn_mk] at h
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, he, rfl⟩

theorem ofMust_rf_eq_snd {r s : Ev Q} (h : (ofMust G).rf r = some (.snd s)) :
    ∃ r' s', r = Ev.ofMust r' ∧ s = Ev.ofMust s' ∧ G.rf r' = some (.snd s') := by
  rcases r.ofMust_or_mem with ⟨r', rfl⟩ | ⟨a, ha⟩
  · rw [ofMust_rf, Option.map_eq_some_iff] at h
    obtain ⟨src, hsrc, he⟩ := h
    cases src with
    | bot => cases he
    | snd s' =>
      simp only [Src.ofMust, Src.snd.injEq] at he
      exact ⟨r', s', rfl, he.symm, hsrc⟩
  · rw [ofMust_rf_mem ha] at h; cases h

/-- Program order of the embedding is Must's. -/
theorem po_ofMust_iff (a b : Must.Ev Q) : (ofMust G).po (Ev.ofMust a) (Ev.ofMust b) ↔ G.po a b := by
  simp only [po, Must.Graph.po, mem_ofMust_events]
  rfl

theorem porfStep_ofMust_iff (a b : Must.Ev Q) :
    (ofMust G).porfStep (Ev.ofMust a) (Ev.ofMust b) ↔ G.porfStep a b := by
  unfold porfStep Must.Graph.porfStep
  rw [po_ofMust_iff]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with ⟨hb, hrf⟩ | ⟨-, hm⟩
    · refine ⟨(mem_ofMust_events b).mp hb, ?_⟩
      obtain ⟨r', s', hr, hs, hrf'⟩ := ofMust_rf_eq_snd hrf
      rw [Ev.ofMust_injective hr, Ev.ofMust_injective hs]
      exact hrf'
    · cases hm
  · exact Or.inl ⟨(mem_ofMust_events b).mpr h.1, by rw [ofMust_rf, h.2]; rfl⟩

theorem porfStep_ofMust_inv {x y : Ev Q} (h : (ofMust G).porfStep x y) :
    ∃ a b, x = Ev.ofMust a ∧ y = Ev.ofMust b := by
  rcases h with ⟨hx, hy, -⟩ | ⟨-, hrf⟩ | ⟨-, hm⟩
  · obtain ⟨a, -, rfl⟩ := exists_of_mem_ofMust hx
    obtain ⟨b, -, rfl⟩ := exists_of_mem_ofMust hy
    exact ⟨a, b, rfl, rfl⟩
  · obtain ⟨r', s', rfl, rfl, -⟩ := ofMust_rf_eq_snd hrf
    exact ⟨s', r', rfl, rfl⟩
  · cases hm

/-- Causality of the embedding is Must's. -/
theorem porf_ofMust_iff (a b : Must.Ev Q) :
    (ofMust G).porf (Ev.ofMust a) (Ev.ofMust b) ↔ G.porf a b := by
  constructor
  · intro h
    -- induct on a general target
    suffices H : ∀ y, (ofMust G).porf (Ev.ofMust a) y → ∀ b, y = Ev.ofMust b → G.porf a b from
      H _ h b rfl
    intro y hy
    induction hy with
    | single h =>
      intro b hb
      subst hb
      exact TransGen.single ((porfStep_ofMust_iff a b).mp h)
    | tail _ h ih =>
      intro b hb
      subst hb
      obtain ⟨c, -, hc, -⟩ := porfStep_ofMust_inv h
      subst hc
      exact TransGen.tail (ih c rfl) ((porfStep_ofMust_iff c b).mp h)
  · exact TransGen.lift Ev.ofMust (fun a b h => (porfStep_ofMust_iff a b).mpr h) a b

/-- With no memory events, `hb` steps are causality steps. -/
theorem hbStep_ofMust_iff (x y : Ev Q) : (ofMust G).hbStep x y ↔ (ofMust G).porfStep x y := by
  unfold hbStep
  refine ⟨fun h => ?_, Or.inl⟩
  rcases h with h | ⟨x, hb⟩ | ⟨x, -, -, hw, -⟩
  · exact h
  · simp [List.Before] at hb
  · simp at hw

/-- With no memory events, `hb = porf`. -/
theorem porf_of_hb_ofMust {x y : Ev Q} (h : TransGen (ofMust G).hbStep x y) : (ofMust G).porf x y := by
  exact TransGen.mono (fun a b h => (hbStep_ofMust_iff a b).mp h) x y h

theorem porf_irrefl_ofMust_iff : (∀ a, ¬ (ofMust G).porf a a) ↔ ∀ a, ¬ G.porf a a := by
  constructor
  · intro h a ha
    exact h _ ((porf_ofMust_iff a a).mpr ha)
  · intro h x hx
    obtain ⟨a, -, rfl, -⟩ := porfStep_ofMust_inv (TransGen.head'_iff.mp hx).choose_spec.1
    exact h a ((porf_ofMust_iff a a).mp hx)

variable [Membership Val Q]

/-- Well-formedness of the embedding is Must's. -/
theorem wf_ofMust_iff : (ofMust G).Wf ↔ G.Wf := by
  constructor
  · intro h
    exact {
      idx_inj := fun e he e' he' ht hi => Ev.ofMust_injective
        (h.idx_inj _ ((mem_ofMust_events e).mpr he) _ ((mem_ofMust_events e').mpr he') ht hi)
      idx_contig := fun e he i hi => by
        obtain ⟨x, hx, hxt, hxi⟩ := h.idx_contig _ ((mem_ofMust_events e).mpr he) i hi
        obtain ⟨y, hy, rfl⟩ := exists_of_mem_ofMust hx
        exact ⟨y, hy, hxt, hxi⟩
      rf_isSome := fun e => by
        have := h.rf_isSome (Ev.ofMust e)
        rw [ofMust_rf, Option.isSome_map, mem_ofMust_events] at this
        exact this
      rf_bot := fun r hr => h.rf_bot (Ev.ofMust r) (by rw [ofMust_rf, hr]; rfl)
      rf_mem := fun r s hr => (mem_ofMust_events s).mp
        (h.rf_mem (Ev.ofMust r) (Ev.ofMust s) (by rw [ofMust_rf, hr]; rfl))
      rf_once := fun r r' s hr hr' => Ev.ofMust_injective
        (h.rf_once (Ev.ofMust r) (Ev.ofMust r') (Ev.ofMust s) (by rw [ofMust_rf, hr]; rfl)
          (by rw [ofMust_rf, hr']; rfl))
      rf_match := fun r s hr => h.rf_match (Ev.ofMust r) (Ev.ofMust s) (by rw [ofMust_rf, hr]; rfl)
      nd_isSome := fun e => by
        have := h.nd_isSome (Ev.ofMust e)
        rw [ofMust_nd, mem_ofMust_events] at this
        exact this
      nd_mem := fun e v hv => h.nd_mem (Ev.ofMust e) v (by rw [ofMust_nd, hv])
      porf_irrefl := porf_irrefl_ofMust_iff.mp h.porf_irrefl }
  · intro h
    exact {
      idx_inj := fun x hx y hy ht hi => by
        obtain ⟨a, ha, rfl⟩ := exists_of_mem_ofMust hx
        obtain ⟨b, hb, rfl⟩ := exists_of_mem_ofMust hy
        rw [h.idx_inj a ha b hb ht hi]
      idx_contig := fun x hx i hi => by
        obtain ⟨a, ha, rfl⟩ := exists_of_mem_ofMust hx
        obtain ⟨b, hb, hbt, hbi⟩ := h.idx_contig a ha i hi
        exact ⟨Ev.ofMust b, (mem_ofMust_events b).mpr hb, hbt, hbi⟩
      rf_isSome := fun x => by
        rcases x.ofMust_or_mem with ⟨a, rfl⟩ | ⟨act, hact⟩
        · rw [ofMust_rf, Option.isSome_map, mem_ofMust_events]
          exact h.rf_isSome a
        · rw [ofMust_rf_mem hact]
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
          exact fun _ => Ev.not_isRecv_of_mem hact
      rf_bot := fun r hr => by
        rcases r.ofMust_or_mem with ⟨a, rfl⟩ | ⟨act, hact⟩
        · rw [ofMust_rf, Option.map_eq_some_iff] at hr
          obtain ⟨src, hsrc, he⟩ := hr
          cases src with
          | bot => exact h.rf_bot a hsrc
          | snd _ => cases he
        · rw [ofMust_rf_mem hact] at hr; cases hr
      rf_mem := fun r s hr => by
        obtain ⟨r', s', rfl, rfl, hrf⟩ := ofMust_rf_eq_snd hr
        exact (mem_ofMust_events s').mpr (h.rf_mem r' s' hrf)
      rf_once := fun r r₂ s hr hr₂ => by
        obtain ⟨a, s', rfl, rfl, hrf⟩ := ofMust_rf_eq_snd hr
        obtain ⟨b, s'', rfl, hs, hrf₂⟩ := ofMust_rf_eq_snd hr₂
        rw [Ev.ofMust_injective hs] at hrf
        rw [h.rf_once a b s'' hrf hrf₂]
      rf_match := fun r s hr => by
        obtain ⟨r', s', rfl, rfl, hrf⟩ := ofMust_rf_eq_snd hr
        exact h.rf_match r' s' hrf
      mrf_isSome := fun x => by
        simp only [ofMust_mrf, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
        intro hx
        obtain ⟨a, -, rfl⟩ := exists_of_mem_ofMust hx
        exact Ev.not_isRead_ofMust a
      mrf_mem := fun r w hm => by cases hm
      nd_isSome := fun x => by
        rcases x.ofMust_or_mem with ⟨a, rfl⟩ | ⟨act, hact⟩
        · rw [ofMust_nd, mem_ofMust_events]
          exact h.nd_isSome a
        · rw [ofMust_nd_mem hact]
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
          exact fun _ => Ev.not_isND_of_mem hact
      nd_mem := fun x v hv => by
        rcases x.ofMust_or_mem with ⟨a, rfl⟩ | ⟨act, hact⟩
        · rw [ofMust_nd] at hv
          exact h.nd_mem a v hv
        · rw [ofMust_nd_mem hact] at hv; cases hv
      co_mem := fun x e => by
        simp only [ofMust_co, List.not_mem_nil, false_iff, not_and]
        intro he
        obtain ⟨a, -, rfl⟩ := exists_of_mem_ofMust he
        exact Ev.not_isWriteOf_ofMust a x
      co_nodup := fun _ => List.nodup_nil
      porf_irrefl := porf_irrefl_ofMust_iff.mpr h.porf_irrefl }

end Graph

/-- SC consistency of an embedded Must graph is Must's well-formedness. -/
theorem consSC_ofMust_iff [Membership Val Q] {G : Must.Graph Q} :
    Model.ConsSC (Graph.ofMust G) ↔ G.Wf := by
  unfold Model.ConsSC
  rw [Graph.wf_ofMust_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, fun x hx => ?_⟩⟩
  have hp : (Graph.ofMust G).porf x x := Graph.porf_of_hb_ofMust hx
  exact (Graph.porf_irrefl_ofMust_iff.mpr h.porf_irrefl) x hp

end Mixed.Pf
