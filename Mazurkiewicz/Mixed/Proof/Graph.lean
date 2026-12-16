import Mazurkiewicz.Mixed.Proof.Event
import Mazurkiewicz.Lib.Rel
import Mazurkiewicz.Lib.Finset
import Mazurkiewicz.Lib.ListOrder

/-!
# Mixed: execution graphs with messages and memory

Representation (mirrors `Must.Graph` [Must/Graph.lean] and `Trust.Graph` [Trust/Graph.lean]):
* `events`, `rf`, `nd` as Must's; `mrf r = some .init | some (.w w)` is Trust's `rf` (memory
  source, `MSrc` mirrors `Trust.Ev`: `init` or a thread write); `co x` is Trust's coherence list
  of the writes to `x` (`init` implicitly first), ordered by `List.Before` of `Lib/ListOrder`.
* The initial memory is a field of the program (`Program.init`), not of the graph (Trust has
  `Graph.mem`): the reference explorer has one location with initial value 0 and the graph never
  changes it.
* Relations: `po`, `rfRel` (Must), `mrfRel`, `coRel`, `frRel` (Trust's, per location);
  `porfStep` = po ∪ rf ∪ mrf, `porf` = its `TransGen`; `hbStep` = porfStep ∪ co ∪ fr, `hb` its
  `TransGen`.
* `Wf`: Must's fields (rf_once for sends only), Trust's `rf_read`/`co_mem`/`co_nodup` for `mrf`
  and `co`, and `porf` irreflexive (Must's `porf_irrefl`).
* `maxWrite x`: Trust's `maxWrite` (the last element of `co x`, else `init`).

The Must types `Must.Src`, `Must.Graph` cannot be reused as such: their events have Must labels
only. `Bridge.lean` proves that Must graphs embed (`Graph.ofMust`) with the same `Wf`, `porf`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation

/-- A message source: `⊥` or a send (Must's `Src` over mixed events). -/
inductive Src (Q : Type)
  | bot
  | snd (s : Ev Q)
  deriving DecidableEq

/-- A memory source: the initial value or a write (Trust's `Ev` over mixed events). -/
inductive MSrc (Q : Type)
  | init
  | w (e : Ev Q)
  deriving DecidableEq

/-- An execution graph with messages and memory. -/
@[ext]
structure Graph (Q : Type) where
  /-- the events -/
  events : Finset (Ev Q)
  /-- the message source of each receive -/
  rf : Ev Q → Option (Src Q)
  /-- the memory source of each read -/
  mrf : Ev Q → Option (MSrc Q)
  /-- the outcome of each ND event -/
  nd : Ev Q → Option Val
  /-- the writes to each location, in coherence order -/
  co : Loc → List (Ev Q)

namespace Graph

variable {Q : Type} [DecidableEq Q] (G : Graph Q)

/-! ### Relations -/

/-- Program order (Must's `po`). -/
def po (a b : Ev Q) : Prop :=
  a ∈ G.events ∧ b ∈ G.events ∧ a.tid = b.tid ∧ a.idx < b.idx

/-- Message reads-from, from the send to the receive (Must's `rfRel`). -/
def rfRel (s r : Ev Q) : Prop := r ∈ G.events ∧ G.rf r = some (.snd s)

/-- Memory reads-from with a thread write, from the write to the read (Trust's `rfRel` without
`init`). -/
def mrfRel (w r : Ev Q) : Prop := r ∈ G.events ∧ G.mrf r = some (.w w)

/-- Coherence (Trust's `coRel` on thread writes). -/
def coRel (a b : Ev Q) : Prop := ∃ x, (G.co x).Before a b

/-- From-read (Trust's `frRel`). -/
def frRel (r w : Ev Q) : Prop :=
  ∃ x, r ∈ G.events ∧ r.IsReadOf x ∧ w ∈ G.co x ∧
    (G.mrf r = some .init ∨ ∃ w₀, G.mrf r = some (.w w₀) ∧ (G.co x).Before w₀ w)

/-- One step of causality: `po`, message `rf`, memory `rf`. -/
def porfStep (a b : Ev Q) : Prop := G.po a b ∨ G.rfRel a b ∨ G.mrfRel a b

/-- One step of happens-before: causality, `co`, `fr`. -/
def hbStep (a b : Ev Q) : Prop := G.porfStep a b ∨ G.coRel a b ∨ G.frRel a b

/-- `porf = (po ∪ rf ∪ mrf)⁺`. -/
def porf : Ev Q → Ev Q → Prop := TransGen G.porfStep

/-- `hb = (po ∪ rf ∪ mrf ∪ co ∪ fr)⁺`. -/
def hb : Ev Q → Ev Q → Prop := TransGen G.hbStep

/-- `E` is causally prefix-closed in `G` (Must's `Closed`). -/
def Closed (E : Finset (Ev Q)) : Prop :=
  Maz.PrefixClosed G.porfStep (↑(G.events ∩ E) : Set (Ev Q))

theorem porfStep_hbStep {a b : Ev Q} (h : G.porfStep a b) : G.hbStep a b := Or.inl h

theorem porf_hb {a b : Ev Q} (h : G.porf a b) : G.hb a b :=
  TransGen.mono (fun _ _ => G.porfStep_hbStep) a b h

theorem closed_iff_porf (E : Finset (Ev Q)) :
    G.Closed E ↔ ∀ ⦃a b⦄, G.porf a b → b ∈ G.events ∩ E → a ∈ G.events ∩ E :=
  ⟨fun h => h.transGen, fun h _ _ hab hb => h (TransGen.single hab) hb⟩

/-! ### Sets -/

/-- The number of events of thread `t`. -/
def cnt (t : Tid) : ℕ := (G.events.filter (fun e => e.tid = t)).card

/-- The sends of the graph. -/
def S : Finset (Ev Q) := G.events.filter Ev.IsSend

/-- The unread sends (Must's `US`). -/
def US : Finset (Ev Q) :=
  G.events.filter (fun s => s.IsSend ∧ ∀ r ∈ G.events, G.rf r ≠ some (.snd s))

@[simp] theorem mem_S {e : Ev Q} : e ∈ G.S ↔ e ∈ G.events ∧ e.IsSend := Finset.mem_filter

theorem mem_US {s : Ev Q} :
    s ∈ G.US ↔ s ∈ G.events ∧ s.IsSend ∧ ∀ r ∈ G.events, G.rf r ≠ some (.snd s) := by
  simp [US]

/-- The last write to `x` in coherence order, or `init` (Trust's `maxWrite`). -/
def maxWrite (x : Loc) : MSrc Q :=
  match (G.co x).getLast? with
  | some e => .w e
  | none => .init

/-- `rf`, `mrf`, `nd` vanish outside the events and `co` lists events (Must's `Supp`, with the
memory components). -/
def Supp : Prop :=
  (∀ e ∉ G.events, G.rf e = none ∧ G.mrf e = none ∧ G.nd e = none) ∧
    ∀ x, ∀ e ∈ G.co x, e ∈ G.events

/-! ### Well-formedness -/

variable [Membership Val Q]

/-- Well-formedness: Must's `Wf` and Trust's memory clauses. -/
structure Wf : Prop where
  /-- an event is determined by its thread and index -/
  idx_inj : ∀ e ∈ G.events, ∀ e' ∈ G.events, e.tid = e'.tid → e.idx = e'.idx → e = e'
  /-- the indices of a thread are contiguous from `0` -/
  idx_contig : ∀ e ∈ G.events, ∀ i < e.idx, ∃ e' ∈ G.events, e'.tid = e.tid ∧ e'.idx = i
  /-- `rf` is defined exactly on the receives -/
  rf_isSome : ∀ e, (G.rf e).isSome ↔ e ∈ G.events ∧ e.IsRecv
  /-- only non-blocking receives read `⊥` -/
  rf_bot : ∀ r, G.rf r = some .bot → r.IsRecvNB
  /-- a message source is an event of the graph -/
  rf_mem : ∀ r s, G.rf r = some (.snd s) → s ∈ G.events
  /-- a send is read at most once -/
  rf_once : ∀ r r' s, G.rf r = some (.snd s) → G.rf r' = some (.snd s) → r = r'
  /-- a source matches its receive -/
  rf_match : ∀ r s, G.rf r = some (.snd s) → s.Matches r
  /-- `mrf` is defined exactly on the reads -/
  mrf_isSome : ∀ e, (G.mrf e).isSome ↔ e ∈ G.events ∧ e.IsRead
  /-- a memory source is a write of the graph to the location of the read -/
  mrf_mem : ∀ r w, G.mrf r = some (.w w) → w ∈ G.events ∧ ∃ x, r.IsReadOf x ∧ w.IsWriteOf x
  /-- `nd` is defined exactly on the ND events -/
  nd_isSome : ∀ e, (G.nd e).isSome ↔ e ∈ G.events ∧ e.IsND
  /-- an outcome is in the set of its label -/
  nd_mem : ∀ e v, G.nd e = some v → v ∈ e.ndSet
  /-- `co x` contains exactly the writes to `x` -/
  co_mem : ∀ x e, e ∈ G.co x ↔ e ∈ G.events ∧ e.IsWriteOf x
  /-- `co x` has no repetition -/
  co_nodup : ∀ x, (G.co x).Nodup
  /-- no causal cycle -/
  porf_irrefl : ∀ a, ¬ G.porf a a

/-- The empty graph. -/
def empty : Graph Q where
  events := ∅
  rf := fun _ => none
  mrf := fun _ => none
  nd := fun _ => none
  co := fun _ => []

theorem empty_wf : (empty : Graph Q).Wf where
  idx_inj := by simp [empty]
  idx_contig := by simp [empty]
  rf_isSome := by simp [empty]
  rf_bot := by simp [empty]
  rf_mem := by simp [empty]
  rf_once := by simp [empty]
  rf_match := by simp [empty]
  mrf_isSome := by simp [empty]
  mrf_mem := by simp [empty]
  nd_isSome := by simp [empty]
  nd_mem := by simp [empty]
  co_mem := by simp [empty]
  co_nodup := by simp [empty]
  porf_irrefl := by
    intro a h
    obtain ⟨c, hc⟩ := Maz.exists_first_of_transGen h
    rcases hc with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> simp [empty] at h1

/-! ### Basic facts -/

variable {G}

theorem Wf.rf_none (hG : G.Wf) {e : Ev Q} (he : e ∉ G.events ∨ ¬ e.IsRecv) : G.rf e = none := by
  have : ¬ (G.rf e).isSome := fun h => by
    have := (hG.rf_isSome e).mp h
    tauto
  simpa using this

theorem Wf.mrf_none (hG : G.Wf) {e : Ev Q} (he : e ∉ G.events ∨ ¬ e.IsRead) :
    G.mrf e = none := by
  have : ¬ (G.mrf e).isSome := fun h => by
    have := (hG.mrf_isSome e).mp h
    tauto
  simpa using this

theorem Wf.nd_none (hG : G.Wf) {e : Ev Q} (he : e ∉ G.events ∨ ¬ e.IsND) : G.nd e = none := by
  have : ¬ (G.nd e).isSome := fun h => by
    have := (hG.nd_isSome e).mp h
    tauto
  simpa using this

theorem Wf.exists_rf (hG : G.Wf) {r : Ev Q} (hr : r ∈ G.events) (hR : r.IsRecv) :
    ∃ x, G.rf r = some x :=
  Option.isSome_iff_exists.mp ((hG.rf_isSome r).mpr ⟨hr, hR⟩)

theorem Wf.exists_mrf (hG : G.Wf) {r : Ev Q} (hr : r ∈ G.events) (hR : r.IsRead) :
    ∃ x, G.mrf r = some x :=
  Option.isSome_iff_exists.mp ((hG.mrf_isSome r).mpr ⟨hr, hR⟩)

theorem Wf.exists_nd (hG : G.Wf) {e : Ev Q} (he : e ∈ G.events) (hN : e.IsND) :
    ∃ v, G.nd e = some v :=
  Option.isSome_iff_exists.mp ((hG.nd_isSome e).mpr ⟨he, hN⟩)

theorem Wf.rf_some (hG : G.Wf) {r : Ev Q} {x : Src Q} (h : G.rf r = some x) :
    r ∈ G.events ∧ r.IsRecv :=
  (hG.rf_isSome r).mp (by simp [h])

theorem Wf.mrf_some (hG : G.Wf) {r : Ev Q} {x : MSrc Q} (h : G.mrf r = some x) :
    r ∈ G.events ∧ r.IsRead :=
  (hG.mrf_isSome r).mp (by simp [h])

theorem Wf.supp (hG : G.Wf) : G.Supp :=
  ⟨fun _ he => ⟨hG.rf_none (Or.inl he), hG.mrf_none (Or.inl he), hG.nd_none (Or.inl he)⟩,
   fun x e he => ((hG.co_mem x e).mp he).1⟩

theorem Wf.co_sub (hG : G.Wf) {x : Loc} {e : Ev Q} (he : e ∈ G.co x) : e ∈ G.events :=
  ((hG.co_mem x e).mp he).1

theorem Wf.mem_of_porfStep (hG : G.Wf) {a b : Ev Q} (h : G.porfStep a b) :
    a ∈ G.events ∧ b ∈ G.events := by
  rcases h with ⟨ha, hb, -⟩ | ⟨hb, hrf⟩ | ⟨hb, hm⟩
  · exact ⟨ha, hb⟩
  · exact ⟨hG.rf_mem b a hrf, hb⟩
  · exact ⟨(hG.mrf_mem b a hm).1, hb⟩

theorem Wf.mem_of_porf (hG : G.Wf) {a b : Ev Q} (h : G.porf a b) :
    a ∈ G.events ∧ b ∈ G.events := by
  induction h with
  | single h => exact hG.mem_of_porfStep h
  | tail _ h ih => exact ⟨ih.1, (hG.mem_of_porfStep h).2⟩

theorem Wf.mem_of_hbStep (hG : G.Wf) {a b : Ev Q} (h : G.hbStep a b) :
    a ∈ G.events ∧ b ∈ G.events := by
  rcases h with h | ⟨x, hab⟩ | ⟨x, hr, -, hw, -⟩
  · exact hG.mem_of_porfStep h
  · exact ⟨hG.co_sub hab.1, hG.co_sub hab.2.1⟩
  · exact ⟨hr, hG.co_sub hw⟩

/-- Two well-formed graphs with the same events that agree on `rf`, `mrf`, `nd` on them and on
`co` are equal (Must's `Wf.ext`). -/
theorem Wf.ext {G' : Graph Q} (hG : G.Wf) (hG' : G'.Wf) (hev : G.events = G'.events)
    (hrf : ∀ e ∈ G.events, G.rf e = G'.rf e) (hmrf : ∀ e ∈ G.events, G.mrf e = G'.mrf e)
    (hnd : ∀ e ∈ G.events, G.nd e = G'.nd e) (hco : G.co = G'.co) : G = G' := by
  apply Graph.ext hev
  · funext e
    by_cases he : e ∈ G.events
    · exact hrf e he
    · rw [hG.rf_none (Or.inl he), hG'.rf_none (Or.inl (hev ▸ he))]
  · funext e
    by_cases he : e ∈ G.events
    · exact hmrf e he
    · rw [hG.mrf_none (Or.inl he), hG'.mrf_none (Or.inl (hev ▸ he))]
  · funext e
    by_cases he : e ∈ G.events
    · exact hnd e he
    · rw [hG.nd_none (Or.inl he), hG'.nd_none (Or.inl (hev ▸ he))]
  · exact hco

/-! ### Counting (Must's proofs) -/

theorem Wf.exists_idx_iff (hG : G.Wf) (t : Tid) (i : ℕ) :
    (∃ e ∈ G.events, e.tid = t ∧ e.idx = i) ↔ i < G.cnt t := by
  set F := G.events.filter (fun e => e.tid = t) with hF
  have hinj : Set.InjOn Ev.idx (F : Set (Ev Q)) := by
    intro e he e' he'
    have he := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he')
    exact fun h => hG.idx_inj e he.1 e' he'.1 (he.2.trans he'.2.symm) h
  have hcard : (F.image Ev.idx).card = G.cnt t := Finset.card_image_of_injOn hinj
  have hdown : ∀ i ∈ F.image Ev.idx, ∀ j < i, j ∈ F.image Ev.idx := by
    intro i hi j hj
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    have he := Finset.mem_filter.mp he
    obtain ⟨e', he', ht, rfl⟩ := hG.idx_contig e he.1 j hj
    exact Finset.mem_image.mpr ⟨e', Finset.mem_filter.mpr ⟨he', ht.trans he.2⟩, rfl⟩
  have hrange := Finset.eq_range_of_downClosed hdown
  rw [hcard] at hrange
  rw [← Finset.mem_range, ← hrange, Finset.mem_image]
  constructor
  · rintro ⟨e, he, ht, hi⟩; exact ⟨e, Finset.mem_filter.mpr ⟨he, ht⟩, hi⟩
  · rintro ⟨e, he, hi⟩
    have he := Finset.mem_filter.mp he
    exact ⟨e, he.1, he.2, hi⟩

theorem Wf.idx_lt_cnt (hG : G.Wf) {e : Ev Q} (he : e ∈ G.events) : e.idx < G.cnt e.tid :=
  (hG.exists_idx_iff e.tid e.idx).mp ⟨e, he, rfl, rfl⟩

theorem Wf.not_mem_of_idx_eq_cnt (hG : G.Wf) {e : Ev Q} (hidx : e.idx = G.cnt e.tid) :
    e ∉ G.events := by
  intro he
  have := hG.idx_lt_cnt he
  omega

theorem Wf.idx_lt_of_idx_eq_cnt (hG : G.Wf) {e b : Ev Q} (hidx : e.idx = G.cnt e.tid)
    (hb : b ∈ G.events) (ht : b.tid = e.tid) : b.idx < e.idx := by
  have := hG.idx_lt_cnt hb
  rw [ht] at this
  omega

/-! ### `maxWrite` -/

omit [Membership Val Q] in
theorem maxWrite_eq_w {x : Loc} {w : Ev Q} :
    G.maxWrite x = .w w ↔ (G.co x).getLast? = some w := by
  unfold maxWrite
  cases (G.co x).getLast? <;> simp

omit [Membership Val Q] in
theorem maxWrite_eq_init {x : Loc} : G.maxWrite x = .init ↔ G.co x = [] := by
  unfold maxWrite
  rw [← List.getLast?_eq_none_iff]
  cases (G.co x).getLast? <;> simp

end Graph

end Mixed.Pf
