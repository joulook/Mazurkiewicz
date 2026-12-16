import Mazurkiewicz.Mixed.Proof.Model
import Mazurkiewicz.Models.Model

/-!
# Mixed M1: the bridge to Trust

A Trust graph is a mixed graph with memory labels only, no message source, no ND outcome
(`Graph.ofTrust`). The translation:

* thread events `⟨t, i, a⟩ ↦ ⟨t, i, .mem a⟩` (`Ev.ofTrust`, injective);
* sources `init ↦ .init`, `th w ↦ .w (ofTrust w)` (`MSrc.ofTrust`);
* `co x ↦ (co x).map ofTrust`;
* the initial memory `G.mem` is not part of the mixed graph: it is `Program.init`,
  so a program over the translated graph must take `P.init = G.mem`. Well-formedness and
  consistency do not mention it.

Trust's `init` event is implicit in the mixed graph. Its edges (`po init e`, `rf` from `init`,
`co` from `init`) all leave `init` and none enters it, so no cycle passes through it
(`acyclic_iff_of_range`). Results:

* `wf_ofTrust_iff`: `(ofTrust G).Wf ↔ G.Wf ∧ Acyclic G.porfStep` (Trust's `Wf` omits causal
  acyclicity, the mixed `Wf` includes it);
* `consSC_ofTrust_iff`: `ConsSC (ofTrust G) ↔ G.Wf ∧ Trust.SC.cons G`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation

/-! ### A generic transfer of acyclicity -/

/-- If every target of `R` is in the range of `f`, `R` is acyclic iff its pullback is. -/
theorem acyclic_iff_of_range {α β : Type*} (f : α → β) (R : β → β → Prop)
    (hR : ∀ x y, R x y → ∃ b, y = f b) :
    Maz.Acyclic R ↔ Maz.Acyclic (fun a b => R (f a) (f b)) := by
  constructor
  · intro h a ha
    exact h (f a) (TransGen.lift f (fun _ _ h => h) a a ha)
  · intro h x hx
    obtain ⟨z, -, hz⟩ := TransGen.tail'_iff.mp hx
    obtain ⟨a, rfl⟩ := hR z x hz
    suffices H : ∀ y, TransGen R (f a) y → ∀ b, y = f b →
        TransGen (fun a b => R (f a) (f b)) a b from h a (H _ hx a rfl)
    intro y hy
    induction hy with
    | single h' =>
      intro b hb; subst hb; exact TransGen.single h'
    | @tail c d hac hcd ih =>
      intro b hb; subst hb
      obtain ⟨z', -, hz'⟩ := TransGen.tail'_iff.mp hac
      obtain ⟨c', rfl⟩ := hR z' _ hz'
      exact TransGen.tail (ih c' rfl) hcd

/-- `Before` under an injective map. -/
theorem before_map_iff {α β : Type*} [DecidableEq α] [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {a b : α} :
    ∀ l : List α, (l.map f).Before (f a) (f b) ↔ l.Before a b
  | [] => by simp [List.Before]
  | h :: t => by
    rw [List.map_cons, List.before_cons_iff, List.before_cons_iff, before_map_iff hf t]
    simp only [hf.eq_iff, ne_eq, List.mem_map, exists_eq_right]

variable {Q : Type} [DecidableEq Q]

/-! ### The translation -/

namespace Ev

/-- Trust's thread events as mixed events with a memory label. -/
def ofTrust (e : Trust.TEv) : Ev Q := ⟨e.tid, e.idx, .mem e.act⟩

theorem ofTrust_injective : Function.Injective (ofTrust (Q := Q)) := by
  intro a b h
  cases a; cases b
  simp only [ofTrust, mk.injEq, Lab.mem.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- The Trust event of a memory event. -/
def toTrust? (e : Ev Q) : Option Trust.TEv :=
  match e.lab with
  | .mem a => some ⟨e.tid, e.idx, a⟩
  | .msg _ => none

@[simp] theorem toTrust?_ofTrust (e : Trust.TEv) : (ofTrust e : Ev Q).toTrust? = some e := by
  cases e; rfl

theorem ofTrust_or_msg (e : Ev Q) : (∃ e', e = ofTrust e') ∨ ∃ l, e.lab = .msg l := by
  obtain ⟨t, i, l⟩ := e
  cases l with
  | msg l => exact Or.inr ⟨l, rfl⟩
  | mem a => exact Or.inl ⟨⟨t, i, a⟩, rfl⟩

theorem toTrust?_of_msg {e : Ev Q} {l : Must.Lab Q} (h : e.lab = .msg l) : e.toTrust? = none := by
  simp [toTrust?, h]

theorem not_isRecv_ofTrust (e : Trust.TEv) : ¬ (ofTrust e : Ev Q).IsRecv := id
theorem not_isND_ofTrust (e : Trust.TEv) : ¬ (ofTrust e : Ev Q).IsND := id

theorem isRead_ofTrust (e : Trust.TEv) : (ofTrust e : Ev Q).IsRead ↔ e.IsRead := Iff.rfl

theorem isReadOf_ofTrust (e : Trust.TEv) (x : Loc) : (ofTrust e : Ev Q).IsReadOf x ↔ e.act = .read x := by
  simp [IsReadOf, ofTrust]

theorem isWriteOf_ofTrust (e : Trust.TEv) (x : Loc) :
    (ofTrust e : Ev Q).IsWriteOf x ↔ ∃ v, e.act = .write x v := by
  simp [IsWriteOf, ofTrust]

theorem isRead_of_msg {e : Ev Q} {l : Must.Lab Q} (h : e.lab = .msg l) : ¬ e.IsRead := by
  simp [IsRead, h, Lab.LiftT]

end Ev

/-- Trust's sources as memory sources. -/
def MSrc.ofTrust : Trust.Ev → MSrc Q
  | .init => .init
  | .th e => .w (Ev.ofTrust e)

theorem MSrc.ofTrust_injective : Function.Injective (MSrc.ofTrust (Q := Q)) := by
  intro a b h
  cases a <;> cases b <;> simp only [MSrc.ofTrust, reduceCtorEq, MSrc.w.injEq] at h
  · rfl
  · rw [Ev.ofTrust_injective h]

namespace Graph

/-- A Trust graph as a mixed graph (its `mem` goes to `Program.init`). -/
def ofTrust (G : Trust.Graph) : Graph Q where
  events := G.events.map ⟨Ev.ofTrust, Ev.ofTrust_injective⟩
  rf := fun _ => none
  mrf := fun e => match e.toTrust? with
    | some e' => (G.rf e').map MSrc.ofTrust
    | none => none
  nd := fun _ => none
  co := fun x => (G.co x).map Ev.ofTrust

variable {G : Trust.Graph}

@[simp] theorem ofTrust_mrf (e : Trust.TEv) :
    (ofTrust G : Graph Q).mrf (Ev.ofTrust e) = (G.rf e).map MSrc.ofTrust := by
  simp [ofTrust]

theorem ofTrust_mrf_msg {e : Ev Q} {l : Must.Lab Q} (h : e.lab = .msg l) :
    (ofTrust G : Graph Q).mrf e = none := by
  simp [ofTrust, Ev.toTrust?_of_msg h]

@[simp] theorem ofTrust_rf (e : Ev Q) : (ofTrust G : Graph Q).rf e = none := rfl
@[simp] theorem ofTrust_nd (e : Ev Q) : (ofTrust G : Graph Q).nd e = none := rfl
@[simp] theorem ofTrust_co (x : Loc) : (ofTrust G : Graph Q).co x = (G.co x).map Ev.ofTrust := rfl

@[simp] theorem mem_ofTrust_events (e : Trust.TEv) :
    (Ev.ofTrust e : Ev Q) ∈ (ofTrust G : Graph Q).events ↔ e ∈ G.events := by
  simp [ofTrust]

theorem exists_of_mem_ofTrust {x : Ev Q} (h : x ∈ (ofTrust G : Graph Q).events) :
    ∃ e ∈ G.events, x = Ev.ofTrust e := by
  simp only [ofTrust, Finset.mem_map, Function.Embedding.coeFn_mk] at h
  obtain ⟨e, he, rfl⟩ := h
  exact ⟨e, he, rfl⟩

theorem mem_ofTrust_co {x : Loc} {y : Ev Q} :
    y ∈ (ofTrust G : Graph Q).co x ↔ ∃ e ∈ G.co x, y = Ev.ofTrust e := by
  simp only [ofTrust_co, List.mem_map]
  exact ⟨fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩, fun ⟨e, he, h⟩ => ⟨e, he, h.symm⟩⟩

theorem ofTrust_mrf_eq_w {r w : Ev Q} (h : (ofTrust G : Graph Q).mrf r = some (.w w)) :
    ∃ r' w', r = Ev.ofTrust r' ∧ w = Ev.ofTrust w' ∧ G.rf r' = some (.th w') := by
  rcases r.ofTrust_or_msg with ⟨r', rfl⟩ | ⟨l, hl⟩
  · rw [ofTrust_mrf, Option.map_eq_some_iff] at h
    obtain ⟨src, hsrc, he⟩ := h
    cases src with
    | init => cases he
    | th w' =>
      simp only [MSrc.ofTrust, MSrc.w.injEq] at he
      exact ⟨r', w', rfl, he.symm, hsrc⟩
  · rw [ofTrust_mrf_msg hl] at h; cases h

theorem ofTrust_mrf_iff {r' : Trust.TEv} {s : Trust.Ev} :
    (ofTrust G : Graph Q).mrf (Ev.ofTrust r') = some (MSrc.ofTrust s) ↔ G.rf r' = some s := by
  rw [ofTrust_mrf, Option.map_eq_some_iff]
  constructor
  · rintro ⟨s', h1, h2⟩
    rw [← MSrc.ofTrust_injective h2]; exact h1
  · intro h; exact ⟨s, h, rfl⟩

/-! ### The relations on thread events -/

theorem po_ofTrust_iff (a b : Trust.TEv) :
    (ofTrust G : Graph Q).po (Ev.ofTrust a) (Ev.ofTrust b) ↔ G.po (.th a) (.th b) := by
  simp only [po, Trust.Graph.po, mem_ofTrust_events]
  rfl

theorem mrfRel_ofTrust_iff (a b : Trust.TEv) :
    (ofTrust G : Graph Q).mrfRel (Ev.ofTrust a) (Ev.ofTrust b) ↔ G.rfRel (.th a) (.th b) := by
  unfold mrfRel Trust.Graph.rfRel
  rw [mem_ofTrust_events]
  change _ ∧ (ofTrust G : Graph Q).mrf (Ev.ofTrust b) = some (MSrc.ofTrust (.th a)) ↔ _
  rw [ofTrust_mrf_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨b, rfl, h1, h2⟩
  · rintro ⟨e, he, h1, h2⟩
    cases he; exact ⟨h1, h2⟩

theorem not_rfRel_ofTrust (a b : Ev Q) : ¬ (ofTrust G : Graph Q).rfRel a b := by
  rintro ⟨-, h⟩; cases h

theorem porfStep_ofTrust_iff (a b : Trust.TEv) :
    (ofTrust G : Graph Q).porfStep (Ev.ofTrust a) (Ev.ofTrust b) ↔ G.porfStep (.th a) (.th b) := by
  unfold porfStep Trust.Graph.porfStep
  rw [po_ofTrust_iff, mrfRel_ofTrust_iff]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact absurd h (not_rfRel_ofTrust _ _)
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

theorem coRel_ofTrust_iff (a b : Trust.TEv) :
    (ofTrust G : Graph Q).coRel (Ev.ofTrust a) (Ev.ofTrust b) ↔ G.coRel (.th a) (.th b) := by
  simp only [coRel, Trust.Graph.coRel, ofTrust_co, before_map_iff Ev.ofTrust_injective]

theorem frRel_ofTrust_iff [Membership Val Q] (hG : G.Wf) (a b : Trust.TEv) :
    (ofTrust G : Graph Q).frRel (Ev.ofTrust a) (Ev.ofTrust b) ↔ G.frRel (.th a) (.th b) := by
  unfold frRel Trust.Graph.frRel
  constructor
  · rintro ⟨x, ha, hrx, hb, hsrc⟩
    refine ⟨a, b, x, rfl, rfl, (mem_ofTrust_events a).mp ha, (Ev.isReadOf_ofTrust a x).mp hrx,
      ?_, ?_⟩
    · obtain ⟨e, he, hbe⟩ := mem_ofTrust_co.mp hb
      rw [Ev.ofTrust_injective hbe]; exact he
    · rcases hsrc with h | ⟨w₀, hw₀, hbw⟩
      · exact Or.inl ((ofTrust_mrf_iff (s := .init)).mp h)
      · obtain ⟨r', w', hr', rfl, hrf⟩ := ofTrust_mrf_eq_w hw₀
        have := Ev.ofTrust_injective hr'
        subst this
        refine Or.inr ⟨w', hrf, ?_⟩
        · rwa [ofTrust_co, before_map_iff Ev.ofTrust_injective] at hbw
  · rintro ⟨e, e', x, he, he', ha, hact, hb, hsrc⟩
    injection he with he
    injection he' with he'
    subst he he'
    refine ⟨x, (mem_ofTrust_events a).mpr ha, (Ev.isReadOf_ofTrust a x).mpr hact,
      mem_ofTrust_co.mpr ⟨b, hb, rfl⟩, ?_⟩
    rcases hsrc with h | ⟨e'', h1, h2⟩
    · exact Or.inl ((ofTrust_mrf_iff (s := .init)).mpr h)
    · refine Or.inr ⟨Ev.ofTrust e'', (ofTrust_mrf_iff (s := .th e'')).mpr h1, ?_⟩
      rwa [ofTrust_co, before_map_iff Ev.ofTrust_injective]

theorem hbStep_ofTrust_iff [Membership Val Q] (hG : G.Wf) (a b : Trust.TEv) :
    (ofTrust G : Graph Q).hbStep (Ev.ofTrust a) (Ev.ofTrust b) ↔ G.scStep (.th a) (.th b) := by
  unfold hbStep Trust.Graph.scStep
  rw [porfStep_ofTrust_iff, coRel_ofTrust_iff, frRel_ofTrust_iff hG]
  unfold Trust.Graph.porfStep
  tauto

/-! ### Every step ends at a thread event -/

theorem trust_porfStep_target {x y : Trust.Ev} (h : G.porfStep x y) : ∃ b, y = .th b := by
  rcases h with h | ⟨e, rfl, -⟩
  · cases x <;> cases y <;> simp [Trust.Graph.po] at h ⊢
  · exact ⟨e, rfl⟩

theorem trust_scStep_target {x y : Trust.Ev} (h : G.scStep x y) : ∃ b, y = .th b := by
  rcases h with h | h | h | ⟨e, e', x, -, rfl, -⟩
  · exact trust_porfStep_target (Or.inl h)
  · exact trust_porfStep_target (Or.inr h)
  · cases x <;> cases y <;> simp [Trust.Graph.coRel] at h ⊢
  · exact ⟨e', rfl⟩

theorem porfStep_ofTrust_target {x y : Ev Q} (h : (ofTrust G : Graph Q).porfStep x y) :
    ∃ b, y = Ev.ofTrust b := by
  rcases h with ⟨-, hy, -⟩ | h | ⟨hy, -⟩
  · obtain ⟨b, -, rfl⟩ := exists_of_mem_ofTrust hy; exact ⟨b, rfl⟩
  · exact absurd h (not_rfRel_ofTrust _ _)
  · obtain ⟨b, -, rfl⟩ := exists_of_mem_ofTrust hy; exact ⟨b, rfl⟩

theorem hbStep_ofTrust_target {x y : Ev Q} (h : (ofTrust G : Graph Q).hbStep x y) :
    ∃ b, y = Ev.ofTrust b := by
  rcases h with h | ⟨l, hb⟩ | ⟨l, -, -, hw, -⟩
  · exact porfStep_ofTrust_target h
  · obtain ⟨e, -, rfl⟩ := mem_ofTrust_co.mp hb.2.1; exact ⟨e, rfl⟩
  · obtain ⟨e, -, rfl⟩ := mem_ofTrust_co.mp hw; exact ⟨e, rfl⟩

/-- Causal acyclicity of the translation is Trust's. -/
theorem acyclic_porfStep_ofTrust_iff :
    Maz.Acyclic (ofTrust G : Graph Q).porfStep ↔ Maz.Acyclic G.porfStep := by
  rw [acyclic_iff_of_range Ev.ofTrust _ (fun _ _ h => porfStep_ofTrust_target h),
    acyclic_iff_of_range Trust.Ev.th _ (fun _ _ h => trust_porfStep_target h)]
  simp only [porfStep_ofTrust_iff]

/-- `hb`-acyclicity of the translation is Trust's SC. -/
theorem acyclic_hbStep_ofTrust_iff [Membership Val Q] (hG : G.Wf) :
    Maz.Acyclic (ofTrust G : Graph Q).hbStep ↔ Trust.SC.cons G := by
  change _ ↔ Maz.Acyclic G.scStep
  rw [acyclic_iff_of_range Ev.ofTrust _ (fun _ _ h => hbStep_ofTrust_target h),
    acyclic_iff_of_range Trust.Ev.th _ (fun _ _ h => trust_scStep_target h)]
  simp only [hbStep_ofTrust_iff hG]

/-! ### Well-formedness and consistency -/

variable [Membership Val Q]

/-- Mixed well-formedness of the translation is Trust's plus causal acyclicity. -/
theorem wf_ofTrust_iff : (ofTrust G : Graph Q).Wf ↔ G.Wf ∧ Maz.Acyclic G.porfStep := by
  rw [← acyclic_porfStep_ofTrust_iff (Q := Q)]
  constructor
  · intro h
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, h.porf_irrefl⟩
    · intro e he e' he' ht hi
      exact Ev.ofTrust_injective (h.idx_inj _ ((mem_ofTrust_events e).mpr he) _
        ((mem_ofTrust_events e').mpr he') ht hi)
    · intro e he i hi
      obtain ⟨x, hx, hxt, hxi⟩ := h.idx_contig _ ((mem_ofTrust_events e).mpr he) i hi
      obtain ⟨y, hy, rfl⟩ := exists_of_mem_ofTrust hx
      exact ⟨y, hy, hxt, hxi⟩
    · intro e he x hact
      have hR : (Ev.ofTrust e : Ev Q).IsRead := by
        change e.act.IsRead; rw [hact]; trivial
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp
        ((h.mrf_isSome _).mpr ⟨(mem_ofTrust_events e).mpr he, hR⟩)
      cases s with
      | init =>
        exact ⟨.init, (ofTrust_mrf_iff (s := .init)).mp hs, trivial⟩
      | w w =>
        obtain ⟨hw, y, hy, hwy⟩ := h.mrf_mem _ _ hs
        obtain ⟨r', w', hr', rfl, hrf⟩ := ofTrust_mrf_eq_w hs
        rw [← Ev.ofTrust_injective hr'] at hrf
        have hyx : y = x := by
          have := (Ev.isReadOf_ofTrust e y).mp hy
          rw [hact] at this; cases this; rfl
        subst hyx
        exact ⟨.th w', hrf, (mem_ofTrust_events w').mp hw, (Ev.isWriteOf_ofTrust w' y).mp hwy⟩
    · intro e he
      have : (ofTrust G : Graph Q).mrf (Ev.ofTrust e) = none := by
        rw [← Option.not_isSome_iff_eq_none, h.mrf_isSome, mem_ofTrust_events, Ev.isRead_ofTrust]
        rintro ⟨h1, h2⟩
        rcases he with he | he
        · exact he h1
        · exact Trust.Act.not_isRead_and_isWrite _ ⟨h2, he⟩
      rw [ofTrust_mrf, Option.map_eq_none_iff] at this
      exact this
    · intro x e
      rw [← Ev.isWriteOf_ofTrust (Q := Q), ← mem_ofTrust_events (Q := Q), ← h.co_mem,
        ofTrust_co, List.mem_map_of_injective Ev.ofTrust_injective]
    · intro x
      exact (List.nodup_map_iff Ev.ofTrust_injective).mp (h.co_nodup x)
  · rintro ⟨h, hac⟩
    exact {
      idx_inj := fun x hx y hy ht hi => by
        obtain ⟨a, ha, rfl⟩ := exists_of_mem_ofTrust hx
        obtain ⟨b, hb, rfl⟩ := exists_of_mem_ofTrust hy
        rw [h.idx_inj a ha b hb ht hi]
      idx_contig := fun x hx i hi => by
        obtain ⟨a, ha, rfl⟩ := exists_of_mem_ofTrust hx
        obtain ⟨b, hb, hbt, hbi⟩ := h.idx_contig a ha i hi
        exact ⟨Ev.ofTrust b, (mem_ofTrust_events b).mpr hb, hbt, hbi⟩
      rf_isSome := fun x => by
        simp only [ofTrust_rf, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
        intro hx
        obtain ⟨a, -, rfl⟩ := exists_of_mem_ofTrust hx
        exact Ev.not_isRecv_ofTrust a
      rf_bot := fun r hr => by cases hr
      rf_mem := fun r s hr => by cases hr
      rf_once := fun r r' s hr => by cases hr
      rf_match := fun r s hr => by cases hr
      mrf_isSome := fun x => by
        rcases x.ofTrust_or_msg with ⟨a, rfl⟩ | ⟨l, hl⟩
        · rw [ofTrust_mrf, Option.isSome_map, mem_ofTrust_events, Ev.isRead_ofTrust]
          constructor
          · intro hs
            by_cases ha : a ∈ G.events
            · refine ⟨ha, ?_⟩
              cases hact : a.act with
              | read x => change a.act.IsRead; rw [hact]; trivial
              | write x v =>
                rw [h.rf_none a (Or.inr (by change a.act.IsWrite; rw [hact]; trivial))] at hs
                cases hs
            · rw [h.rf_none a (Or.inl ha)] at hs; cases hs
          · rintro ⟨ha, hR⟩
            cases hact : a.act with
            | read x =>
              obtain ⟨w, hw, -⟩ := h.rf_read a ha x hact
              rw [hw]; rfl
            | write x v =>
              exfalso; change a.act.IsRead at hR; rw [hact] at hR; exact hR
        · rw [ofTrust_mrf_msg hl]
          simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
          exact fun _ => Ev.isRead_of_msg hl
      mrf_mem := fun r w hm => by
        obtain ⟨r', w', rfl, rfl, hrf⟩ := ofTrust_mrf_eq_w hm
        have hr : r' ∈ G.events := by
          by_contra hn; rw [h.rf_none r' (Or.inl hn)] at hrf; cases hrf
        cases hact : r'.act with
        | read x =>
          obtain ⟨w₂, hw₂, hwx⟩ := h.rf_read r' hr x hact
          rw [hrf] at hw₂; cases hw₂
          obtain ⟨hwE, v, hv⟩ := hwx
          exact ⟨(mem_ofTrust_events w').mpr hwE, x, (Ev.isReadOf_ofTrust r' x).mpr hact,
            (Ev.isWriteOf_ofTrust w' x).mpr ⟨v, hv⟩⟩
        | write x v =>
          rw [h.rf_none r' (Or.inr (by change r'.act.IsWrite; rw [hact]; trivial))] at hrf
          cases hrf
      nd_isSome := fun x => by
        simp only [ofTrust_nd, Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
        intro hx
        obtain ⟨a, -, rfl⟩ := exists_of_mem_ofTrust hx
        exact Ev.not_isND_ofTrust a
      nd_mem := fun x v hv => by cases hv
      co_mem := fun x e => by
        rcases e.ofTrust_or_msg with ⟨a, rfl⟩ | ⟨l, hl⟩
        · rw [ofTrust_co, List.mem_map_of_injective Ev.ofTrust_injective, h.co_mem,
            mem_ofTrust_events, Ev.isWriteOf_ofTrust]
        · constructor
          · intro he
            obtain ⟨a, -, rfl⟩ := mem_ofTrust_co.mp he
            cases hl
          · rintro ⟨he, -⟩
            obtain ⟨a, -, rfl⟩ := exists_of_mem_ofTrust he
            cases hl
      co_nodup := fun x => (List.nodup_map_iff Ev.ofTrust_injective).mpr (h.co_nodup x)
      porf_irrefl := hac }

end Graph

/-- SC consistency of a translated Trust graph is Trust's `Wf ∧ SC.cons`. -/
theorem consSC_ofTrust_iff [Membership Val Q] {G : Trust.Graph} :
    Model.ConsSC (Graph.ofTrust G : Graph Q) ↔ G.Wf ∧ Trust.SC.cons G := by
  unfold Model.ConsSC
  rw [Graph.wf_ofTrust_iff]
  constructor
  · rintro ⟨⟨hw, -⟩, hac⟩
    exact ⟨hw, (Graph.acyclic_hbStep_ofTrust_iff hw).mp hac⟩
  · rintro ⟨hw, hsc⟩
    exact ⟨⟨hw, Trust.SC.porf_acyclic G hw hsc⟩, (Graph.acyclic_hbStep_ofTrust_iff hw).mpr hsc⟩

end Mixed.Pf
