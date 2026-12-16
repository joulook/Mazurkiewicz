import Mazurkiewicz.Mixed.Proof.Ops
import Mazurkiewicz.Must.Exec

/-!
# Mixed: programs, the model interface with typed extension clauses, the SC instance

Consistency for SC with asynchronous messages is `Wf ∧ Acyclic hb`; the asynchronous
communication model adds no condition.

* `Program Q`: Must's `Program` (`Must/Program.lean`) with mixed labels and the initial memory
  `init` (Trust's `Graph.mem`). Its `stop` and `nd_ne` fields are stated with Must's
  `Lab.Stops` and ND sets on message labels. `Graph.ret`: Must's `ret` (message source value
  `Must.Graph.sendVal`, `⊥`, ND outcome) and, for a read, the value of its memory source.
  `retAt`, `traceBefore`, `trace`, `Exec`, `nextEv` are Must's definitions (with Must's
  `encR`/`decR`, reused).
* `Model Q`: Must's `Model` with `ext_plain` split into typed clauses, one per kind of event: `ext_send`,
  `ext_loc`, `ext_nd`, `ext_bot`, `ext_recvB` (Must's), `ext_read` (a read reading `maxWrite`),
  `ext_write` (a write placed `co`-last by `add`). `ext_wex` is out of scope (no exclusives).
* `Model.sc`: SC with asynchronous messages, `cons G := G.Wf ∧ Acyclic G.hbStep`, and the proof
  of every field.
* `Usable`, `availM`, `nextP` (the scheduler `nextX` without the mate rule, which needs exclusives):
  Must's definitions over the mixed model.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation

variable {Q : Type}

/-! ### Returned values and traces -/

namespace Graph

variable (G : Graph Q)

/-- The value returned by `e` (Must's `ret`, and the value read by a read; `μ` is the initial
memory). -/
def ret (μ : Loc → Val) (e : Ev Q) : Option Val :=
  match G.rf e with
  | some (.snd s) => match s.lab with
    | .msg l => Must.Graph.sendVal l
    | .mem _ => none
  | some .bot => none
  | none => match G.mrf e with
    | some .init => e.lab.loc?.map μ
    | some (.w w) => some w.wval
    | none => G.nd e

/-- The value returned by the event `(t, i)` (Must's `retAt`). -/
def retAt (μ : Loc → Val) (t : Tid) (i : ℕ) : Option Val :=
  Must.Graph.decR ((G.events.filter (fun e => e.tid = t ∧ e.idx = i)).sup
    (fun e => Must.Graph.encR (G.ret μ e)))

/-- The values returned by the first `i` events of thread `t`. -/
def traceBefore (μ : Loc → Val) (t : Tid) (i : ℕ) : List (Option Val) :=
  (List.range i).map (G.retAt μ t)

/-- The trace of thread `t`. -/
def trace (μ : Loc → Val) (t : Tid) : List (Option Val) := G.traceBefore μ t (G.cnt t)

variable {G}

theorem retAt_congr {G' : Graph Q} {μ : Loc → Val} {t : Tid} {j : ℕ}
    (hev : ∀ x : Ev Q, x.tid = t → x.idx = j → (x ∈ G.events ↔ x ∈ G'.events))
    (hrn : ∀ x ∈ G.events, x.tid = t → x.idx = j →
      G.rf x = G'.rf x ∧ G.mrf x = G'.mrf x ∧ G.nd x = G'.nd x) :
    G.retAt μ t j = G'.retAt μ t j := by
  unfold retAt
  have hf : G.events.filter (fun e => e.tid = t ∧ e.idx = j) =
      G'.events.filter (fun e => e.tid = t ∧ e.idx = j) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h, h1, h2⟩; exact ⟨(hev x h1 h2).mp h, h1, h2⟩
    · rintro ⟨h, h1, h2⟩; exact ⟨(hev x h1 h2).mpr h, h1, h2⟩
  congr 1
  refine Finset.sup_congr hf (fun x hx => ?_)
  rw [← hf] at hx
  obtain ⟨hx, h1, h2⟩ := Finset.mem_filter.mp hx
  obtain ⟨hr, hm, hn⟩ := hrn x hx h1 h2
  unfold ret
  rw [hr, hm, hn]

theorem traceBefore_congr {G' : Graph Q} {μ : Loc → Val} {t : Tid} {i : ℕ}
    (h : ∀ j < i, G.retAt μ t j = G'.retAt μ t j) : G.traceBefore μ t i = G'.traceBefore μ t i :=
  List.map_congr_left fun j hj => h j (List.mem_range.mp hj)

end Graph

/-! ### Programs -/

/-- A program (Must's `Program` with mixed labels and an initial memory). -/
structure Program (Q : Type) where
  /-- the threads, in thread order -/
  threads : List Tid
  /-- no thread is listed twice -/
  nodup : threads.Nodup
  /-- the next label of a thread after a trace -/
  step : Tid → List (Option Val) → Option (Lab Q)
  /-- the initial memory -/
  init : Loc → Val
  /-- a thread outside the list has no first action -/
  step_none : ∀ t, t ∉ threads → step t [] = none
  /-- no action after `block`, `error`, or a blocking receive that returned `⊥` (Must's) -/
  stop : ∀ t u l, step t u = some (.msg l) → Must.Lab.Stops l → step t (u ++ [none]) = none
  /-- an ND label has a non-empty set -/
  nd_ne : ∀ t u S, step t u = some (.msg (.nd S)) → S.Nonempty

namespace Program

variable [DecidableEq Q] (P : Program Q)

/-- `G` is an execution of `P` (Must's `Exec`). -/
def Exec (G : Graph Q) : Prop :=
  ∀ e ∈ G.events, P.step e.tid (G.traceBefore P.init e.tid e.idx) = some e.lab

/-- The next event of thread `t` in `G` (Must's `nextEv`). -/
def nextEv (G : Graph Q) (t : Tid) : Option (Ev Q) :=
  (P.step t (G.trace P.init t)).map (fun l => ⟨t, G.cnt t, l⟩)

/-- Must's `exec_of_agree`. -/
theorem exec_of_agree {G G' : Graph Q} (hE : P.Exec G)
    (h : ∀ x ∈ G'.events, x ∈ G.events ∧ ∀ y : Ev Q, y.tid = x.tid → y.idx < x.idx →
      (y ∈ G.events ↔ y ∈ G'.events) ∧
        (y ∈ G.events → G.rf y = G'.rf y ∧ G.mrf y = G'.mrf y ∧ G.nd y = G'.nd y)) :
    P.Exec G' := by
  intro x hx
  obtain ⟨hxG, hy⟩ := h x hx
  have htr : G.traceBefore P.init x.tid x.idx = G'.traceBefore P.init x.tid x.idx :=
    Graph.traceBefore_congr fun j hj => Graph.retAt_congr
      (fun y h1 h2 => (hy y h1 (h2 ▸ hj)).1)
      (fun y hyG h1 h2 => (hy y h1 (h2 ▸ hj)).2 hyG)
  rw [← htr]
  exact hE x hxG

theorem idx_of_nextEv {G : Graph Q} {t : Tid} {e : Ev Q} (h : P.nextEv G t = some e) :
    e.idx = G.cnt e.tid := by
  unfold nextEv at h
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

end Program

/-! ### The model interface -/

/-- A model whose write clauses depend on the program (`Model` without `ext_write`). -/
structure ModelX (Q : Type) [DecidableEq Q] [Membership Val Q] where
  /-- the consistency predicate -/
  cons : Graph Q → Prop
  /-- consistent graphs are well-formed -/
  wf : ∀ G, cons G → G.Wf
  /-- the empty graph is consistent -/
  empty : cons Graph.empty
  /-- prefix-closedness: restriction to a `porf`-closed set -/
  prefixClosed : ∀ G E, cons G → G.Closed E → cons (G.restrict E)
  /-- a fresh send extends -/
  ext_send : ∀ G (e : Ev Q), cons G → e.idx = G.cnt e.tid → e.IsSend →
    cons (G.add e none none none)
  /-- a fresh block or error event extends -/
  ext_loc : ∀ G (e : Ev Q), cons G → e.idx = G.cnt e.tid → e.IsLoc →
    cons (G.add e none none none)
  /-- a fresh ND event extends with every outcome of its set -/
  ext_nd : ∀ G (e : Ev Q) v, cons G → e.idx = G.cnt e.tid → e.IsND → v ∈ e.ndSet →
    cons (G.add e none none (some v))
  /-- a fresh non-blocking receive extends with `⊥` -/
  ext_bot : ∀ G (e : Ev Q), cons G → e.idx = G.cnt e.tid → e.IsRecvNB →
    cons (G.add e (some .bot) none none)
  /-- a fresh blocking receive has a consistent source, or every matching send is read -/
  ext_recvB : ∀ G (e : Ev Q), cons G → e.idx = G.cnt e.tid → e.IsRecvB →
    (∃ s ∈ G.S, cons (G.add e (some (.snd s)) none none)) ∨
      (∀ s ∈ G.S, s.Matches e → ∃ r ∈ G.events, G.rf r = some (.snd s))
  /-- a fresh read extends reading the `co`-last write of its location -/
  ext_read : ∀ G (e : Ev Q) x, cons G → e.idx = G.cnt e.tid → e.IsReadOf x →
    cons (G.add e none (some (G.maxWrite x)) none)

/-- A memory and communication model (Must's `Model`, with typed extension clauses, one
per kind of event): a `ModelX` with the write clause. -/
structure Model (Q : Type) [DecidableEq Q] [Membership Val Q] extends ModelX Q where
  /-- a fresh write extends placed `co`-last -/
  ext_write : ∀ G (e : Ev Q) x, cons G → e.idx = G.cnt e.tid → e.IsWriteOf x →
    cons (G.add e none none none)

instance {Q : Type} [DecidableEq Q] [Membership Val Q] : CoeOut (Model Q) (ModelX Q) :=
  ⟨Model.toModelX⟩

/-! ### Happens-before under an addition -/

namespace Graph

variable [DecidableEq Q] {G : Graph Q} {e : Ev Q} {src : Option (Src Q)}
  {msrc : Option (MSrc Q)} {out : Option Val}

theorem co_add_cases (x : Loc) :
    (G.add e src msrc out).co x = G.co x ∨ (e.IsWriteOf x ∧ (G.add e src msrc out).co x = G.co x ++ [e]) := by
  rw [add_co]
  split_ifs with h
  · exact Or.inr ⟨h, rfl⟩
  · exact Or.inl rfl

variable [Membership Val Q]

theorem Wf.before_add (hG : G.Wf) (hidx : e.idx = G.cnt e.tid) {x : Loc} {a b : Ev Q}
    (h : ((G.add e src msrc out).co x).Before a b) : (G.co x).Before a b ∨ b = e := by
  have he := hG.not_mem_of_idx_eq_cnt hidx
  rcases co_add_cases (G := G) (e := e) (src := src) (msrc := msrc) (out := out) x with h' | ⟨-, h'⟩
  · rw [h'] at h; exact Or.inl h
  · rw [h', List.before_append_singleton_iff (fun h => he (hG.co_sub h))] at h
    rcases h with h | ⟨-, h⟩
    · exact Or.inl h
    · exact Or.inr h

theorem Wf.mem_co_add (hG : G.Wf) {x : Loc} {a : Ev Q} (h : a ∈ (G.add e src msrc out).co x) :
    a ∈ G.co x ∨ a = e := by
  rcases co_add_cases (G := G) (e := e) (src := src) (msrc := msrc) (out := out) x with h' | ⟨-, h'⟩
  · rw [h'] at h; exact Or.inl h
  · rw [h', List.mem_append, List.mem_singleton] at h; exact h

/-- A happens-before step of an addition that does not start at the new event is a step of the
graph or ends in the new event. -/
theorem Wf.hbStep_add_cases (hG : G.Wf) (hidx : e.idx = G.cnt e.tid) {a b : Ev Q}
    (h : (G.add e src msrc out).hbStep a b) (hae : a ≠ e) : G.hbStep a b ∨ b = e := by
  rcases h with h | ⟨x, h⟩ | ⟨x, hr, hrx, hw, hsrc⟩
  · exact (hG.porfStep_add_cases hidx h).imp_left Or.inl
  · exact (hG.before_add hidx h).imp_left fun h => Or.inr (Or.inl ⟨x, h⟩)
  · by_cases hbe : b = e
    · exact Or.inr hbe
    · left; right; right
      rw [add_events, Finset.mem_insert] at hr
      have hbx := (hG.mem_co_add hw).resolve_right hbe
      have hr := hr.resolve_left hae
      rw [add_mrf, Function.update_of_ne hae] at hsrc
      refine ⟨x, hr, hrx, hbx, ?_⟩
      rcases hsrc with h1 | ⟨w₀, h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨w₀, h1, ((hG.before_add hidx h2).resolve_right hbe)⟩

/-- The new event has no outgoing happens-before step when its sources are in the graph and a
read reads the `co`-last write of its location (the maximal extension). -/
theorem Wf.not_hbStep_add_left (hG : G.Wf) (hidx : e.idx = G.cnt e.tid)
    (hsrc : ∀ s, src = some (.snd s) → s ∈ G.events)
    (hmsrc : msrc = none ∨ ∃ x, e.IsReadOf x ∧ msrc = some (G.maxWrite x)) (b : Ev Q) :
    ¬ (G.add e src msrc out).hbStep e b := by
  have he := hG.not_mem_of_idx_eq_cnt hidx
  have hmw : ∀ w, msrc = some (.w w) → w ∈ G.events := by
    intro w hw
    rcases hmsrc with h | ⟨x, -, h⟩
    · rw [h] at hw; cases hw
    · rw [h, Option.some.injEq, maxWrite_eq_w] at hw
      exact hG.co_sub (List.mem_of_getLast? hw)
  rintro (h | ⟨x, h⟩ | ⟨x, -, hrx, hw, hs⟩)
  · exact hG.not_porfStep_add_left hidx hsrc hmw b h
  · -- `e` is last in its coherence list, or not in it
    rcases co_add_cases (G := G) (e := e) (src := src) (msrc := msrc) (out := out) x with h' | ⟨-, h'⟩
    · rw [h'] at h; exact he (hG.co_sub h.1)
    · rw [h', List.before_append_singleton_iff (fun h => he (hG.co_sub h))] at h
      rcases h with h | ⟨h, -⟩
      · exact he (hG.co_sub h.1)
      · exact he (hG.co_sub h)
  · rw [add_mrf, Function.update_self] at hs
    have hnw : ¬ e.IsWriteOf x := hrx.not_isWrite ∘ Ev.IsWriteOf.isWrite
    have hco : (G.add e src msrc out).co x = G.co x := by rw [add_co, if_neg hnw]
    rw [hco] at hw
    rcases hmsrc with h | ⟨y, hy, h⟩
    · rw [h] at hs; rcases hs with h | ⟨_, h, _⟩ <;> cases h
    · rw [h] at hs
      have hxy := hrx.loc_eq hy
      subst hxy
      rcases hs with h | ⟨w₀, h1, h2⟩
      · rw [Option.some.injEq, maxWrite_eq_init] at h
        rw [h] at hw; exact List.not_mem_nil hw
      · rw [Option.some.injEq, maxWrite_eq_w] at h1
        rw [add_co, if_neg hnw] at h2
        have hne : G.co x ≠ [] := List.ne_nil_of_mem hw
        rw [List.getLast?_eq_getLast hne, Option.some.injEq] at h1
        exact List.not_before_getLast (hG.co_nodup x) hne b (h1 ▸ h2)

/-- Adding a maximal event keeps `hb` acyclic. -/
theorem Wf.acyclic_add (hG : G.Wf) (hidx : e.idx = G.cnt e.tid) (hac : Maz.Acyclic G.hbStep)
    (hsrc : ∀ s, src = some (.snd s) → s ∈ G.events)
    (hmsrc : msrc = none ∨ ∃ x, e.IsReadOf x ∧ msrc = some (G.maxWrite x)) :
    Maz.Acyclic (G.add e src msrc out).hbStep := by
  have hsink := hG.not_hbStep_add_left (out := out) hidx hsrc hmsrc
  refine Maz.Acyclic.of_sink hac (fun a b h => ?_) hsink
  by_cases hae : a = e
  · subst hae; exact absurd h (hsink b)
  · exact hG.hbStep_add_cases hidx h hae

end Graph

/-! ### SC with asynchronous messages -/

namespace Model

variable [DecidableEq Q] [Membership Val Q]

/-- SC consistency with asynchronous messages (without exclusive accesses):
well-formed and `hb` acyclic. -/
def ConsSC (G : Graph Q) : Prop := G.Wf ∧ Maz.Acyclic G.hbStep

theorem ext_aux {G : Graph Q} {e : Ev Q} {src : Option (Src Q)} {msrc : Option (MSrc Q)}
    {out : Option Val} (hG : ConsSC G) (hidx : e.idx = G.cnt e.tid)
    (hsrc : src.isSome ↔ e.IsRecv)
    (hbot : src = some .bot → e.IsRecvNB)
    (hsnd : ∀ s, src = some (.snd s) → s ∈ G.US ∧ s.Matches e)
    (hmsrc : msrc = none ∨ ∃ x, e.IsReadOf x ∧ msrc = some (G.maxWrite x))
    (hmr : msrc.isSome ↔ e.IsRead)
    (hout : out.isSome ↔ e.IsND)
    (hval : ∀ v, out = some v → v ∈ e.ndSet) :
    ConsSC (G.add e src msrc out) := by
  have hw : ∀ w, msrc = some (.w w) → w ∈ G.events ∧ ∃ x, e.IsReadOf x ∧ w.IsWriteOf x := by
    intro w h
    rcases hmsrc with h' | ⟨x, hx, h'⟩
    · rw [h'] at h; cases h
    · rw [h', Option.some.injEq, Graph.maxWrite_eq_w] at h
      have hm := List.mem_of_getLast? h
      exact ⟨hG.1.co_sub hm, x, hx, ((hG.1.co_mem x w).mp hm).2⟩
  exact ⟨hG.1.add hidx hsrc hbot hsnd hmr hw hout hval,
    hG.1.acyclic_add hidx hG.2 (fun s hs => ((G.mem_US).mp (hsnd s hs).1).1) hmsrc⟩

/-- SC with asynchronous messages is a model. -/
def sc : Model Q where
  cons := ConsSC
  wf := fun _ h => h.1
  empty := ⟨Graph.empty_wf, fun a h => by
    obtain ⟨c, hc⟩ := Maz.exists_first_of_transGen h
    exact absurd (Graph.empty_wf.mem_of_hbStep hc).1 (by simp [Graph.empty])⟩
  prefixClosed := fun G E hG hE =>
    ⟨hG.1.restrict hE, hG.2.mono fun _ _ => Graph.hbStep_restrict_le E⟩
  ext_send := fun G e hG hidx hS => ext_aux hG hidx (by simp [hS.not_isRecv]) (by simp)
    (by simp) (Or.inl rfl) (by simpa using fun h => Ev.IsRead.not_liftM h hS) (by simp [hS.not_isND])
    (by simp)
  ext_loc := fun G e hG hidx hL => ext_aux hG hidx (by simp [hL.not_isRecv]) (by simp)
    (by simp) (Or.inl rfl) (by simpa using fun h => Ev.IsRead.not_liftM h hL) (by simp [hL.not_isND])
    (by simp)
  ext_nd := fun G e v hG hidx hN hv => ext_aux hG hidx (by simp [hN.not_isRecv]) (by simp)
    (by simp) (Or.inl rfl) (by simpa using fun h => Ev.IsRead.not_liftM h hN) (by simp [hN])
    (by simp [hv])
  ext_bot := fun G e hG hidx hNB => ext_aux hG hidx (by simp [hNB.isRecv]) (fun _ => hNB)
    (by simp) (Or.inl rfl) (by simpa using fun h => Ev.IsRead.not_liftM h hNB)
    (by simp [hNB.isRecv.not_isND]) (by simp)
  ext_recvB := fun G e hG hidx hB => by
    by_cases hex : ∃ s ∈ G.US, s.Matches e
    · obtain ⟨s, hs, hm⟩ := hex
      refine Or.inl ⟨s, (G.mem_S).mpr ⟨((G.mem_US).mp hs).1, ((G.mem_US).mp hs).2.1⟩, ?_⟩
      exact ext_aux hG hidx (by simp [hB.isRecv]) (by simp)
        (fun s' h => by cases h; exact ⟨hs, hm⟩) (Or.inl rfl)
        (by simpa using fun h => Ev.IsRead.not_liftM h hB) (by simp [hB.isRecv.not_isND])
        (by simp)
    · refine Or.inr fun s hs hm => ?_
      by_contra hn
      push_neg at hn
      exact hex ⟨s, (G.mem_US).mpr ⟨((G.mem_S).mp hs).1, ((G.mem_S).mp hs).2, hn⟩, hm⟩
  ext_read := fun G e x hG hidx hx => ext_aux hG hidx
    (by simpa using hx.isRead.not_isRecv) (by simp) (by simp)
    (Or.inr ⟨x, hx, rfl⟩) (by simp [hx.isRead])
    (by simpa using hx.isRead.not_isND) (by simp)
  ext_write := fun G e x hG hidx hx => ext_aux hG hidx
    (by simpa using hx.isWrite.not_isRecv) (by simp) (by simp)
    (Or.inl rfl) (by simpa using hx.not_isRead)
    (by simpa using hx.isWrite.not_isND) (by simp)

/-! ### Availability and the scheduler (Must's `Usable`, `availM`, `nextP`) -/

variable (M : Model Q) (P : Program Q)

/-- The fresh event `e` can be added: not a blocking receive, or it has a consistent source. -/
def Usable (G : Graph Q) (e : Ev Q) : Prop :=
  ¬ e.IsRecvB ∨ ∃ s ∈ G.S, M.cons (G.add e (some (.snd s)) none none)

/-- The usable next events of the threads, in thread order. -/
noncomputable def availM (G : Graph Q) : List (Ev Q) :=
  P.threads.filterMap fun t =>
    (P.nextEv G t).filter (fun e => @decide (M.Usable G e) (Classical.propDecidable _))

/-- The scheduler `nextX` without the mate rule: the first usable next event in thread order. -/
noncomputable def nextP (G : Graph Q) : Option (Ev Q) := (M.availM P G).head?

/-- Full: no usable event. -/
def FullM (G : Graph Q) : Prop := M.availM P G = []

variable {M P}

theorem mem_availM_iff' {G : Graph Q} {e : Ev Q} :
    e ∈ M.availM P G ↔ ∃ t ∈ P.threads, P.nextEv G t = some e ∧ M.Usable G e := by
  unfold availM
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp h
    exact ⟨t, ht, h1, @of_decide_eq_true _ (Classical.propDecidable _) h2⟩
  · rintro ⟨t, ht, h1, h2⟩
    refine ⟨t, ht, Option.filter_eq_some_iff.mpr ⟨h1, ?_⟩⟩
    exact @decide_eq_true _ (Classical.propDecidable _) h2

theorem mem_availM_of_nextP {G : Graph Q} {e : Ev Q} (h : M.nextP P G = some e) :
    e ∈ M.availM P G := List.mem_of_mem_head? h

theorem exists_nextEv_of_nextP {G : Graph Q} {e : Ev Q} (h : M.nextP P G = some e) :
    ∃ t, P.nextEv G t = some e := by
  obtain ⟨t, -, h1, -⟩ := mem_availM_iff'.mp (mem_availM_of_nextP h)
  exact ⟨t, h1⟩

end Model


/-! ### Availability and the scheduler for `ModelX` -/

variable [DecidableEq Q] [Membership Val Q]

namespace ModelX

variable (M : ModelX Q) (P : Program Q)

/-- `Model.Usable` for `ModelX`. -/
def Usable (G : Graph Q) (e : Ev Q) : Prop :=
  ¬ e.IsRecvB ∨ ∃ s ∈ G.S, M.cons (G.add e (some (.snd s)) none none)

/-- `Model.availM` for `ModelX`. -/
noncomputable def availM (G : Graph Q) : List (Ev Q) :=
  P.threads.filterMap fun t =>
    (P.nextEv G t).filter (fun e => @decide (M.Usable G e) (Classical.propDecidable _))

/-- `Model.nextP` for `ModelX`: the first usable next event in thread order. -/
noncomputable def nextP (G : Graph Q) : Option (Ev Q) := (M.availM P G).head?

/-- Full: no usable event. Fullness is relative to the program as given, which for a bounded
program includes its cutoff: if the cutoff falls between an exclusive read and its write, a full
graph contains the read and no write, since the cutoff removes the mate. -/
def FullM (G : Graph Q) : Prop := M.availM P G = []

variable {M P}

/-- `Model.mem_availM_iff'` for `ModelX`. -/
theorem mem_availM_iff' {G : Graph Q} {e : Ev Q} :
    e ∈ M.availM P G ↔ ∃ t ∈ P.threads, P.nextEv G t = some e ∧ M.Usable G e := by
  unfold availM
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp h
    exact ⟨t, ht, h1, @of_decide_eq_true _ (Classical.propDecidable _) h2⟩
  · rintro ⟨t, ht, h1, h2⟩
    refine ⟨t, ht, Option.filter_eq_some_iff.mpr ⟨h1, ?_⟩⟩
    exact @decide_eq_true _ (Classical.propDecidable _) h2

/-- `Model.mem_availM_of_nextP` for `ModelX`. -/
theorem mem_availM_of_nextP {G : Graph Q} {e : Ev Q} (h : M.nextP P G = some e) :
    e ∈ M.availM P G := List.mem_of_mem_head? h

/-- `Model.nextP_eq_none_iff` for `ModelX`. -/
theorem nextP_eq_none_iff {G : Graph Q} : M.nextP P G = none ↔ M.FullM P G :=
  List.head?_eq_none_iff

end ModelX

/-- The semantics (`Model.Sem` for `ModelX`): well-formed, consistent, full executions. Full is
`FullM`, relative to the program with its cutoff: a terminal graph of a bounded program need not
complete every read-modify-write call it starts. -/
def ModelX.SemE (M : ModelX Q) (P : Program Q) (G : Graph Q) : Prop :=
  G.Wf ∧ P.Exec G ∧ M.cons G ∧ M.FullM P G

/-- The selection part of a scheduler contract, for the writes `pend` that must go first. -/
structure SchedSel (M : ModelX Q) (P : Program Q) (pend : Graph Q → Ev Q → Prop)
    (next : Graph Q → Option (Ev Q)) : Prop where
  /-- the chosen event is usable -/
  avail : ∀ G e, next G = some e → e ∈ M.availM P G
  /-- no event is chosen iff the graph is full -/
  none_iff : ∀ G, next G = none ↔ M.FullM P G
  /-- a write that must go first is a write -/
  pend_write : ∀ G w, pend G w → w.IsWrite
  /-- a write that must go first is usable -/
  pend_avail : ∀ G w, pend G w → w ∈ M.availM P G
  /-- if some write must go first, such a write is chosen -/
  pend_first : ∀ G, (∃ w, pend G w) → ∃ w, pend G w ∧ next G = some w
  /-- otherwise the first usable event is chosen -/
  else_first : ∀ G, (¬ ∃ w, pend G w) → next G = M.nextP P G

section Sched

variable {M : ModelX Q} {R : Program Q} {pend : Graph Q → Ev Q → Prop}
  {next : Graph Q → Option (Ev Q)}

/-- `nextP` satisfies the selection contract with no write that must go first. -/
theorem schedSel_nextP (M : ModelX Q) (R : Program Q) :
    SchedSel M R (fun _ _ => False) (M.nextP R) where
  avail _ _ h := ModelX.mem_availM_of_nextP h
  none_iff _ := ModelX.nextP_eq_none_iff
  pend_write _ _ h := h.elim
  pend_avail _ _ h := h.elim
  pend_first _ h := by obtain ⟨_, h⟩ := h; exact h.elim
  else_first _ _ := rfl

/-- Freshness and program agreement of the chosen event. -/
theorem SchedSel.nextEv_of_next (hS : SchedSel M R pend next) {G : Graph Q} {e : Ev Q}
    (h : next G = some e) : R.nextEv G e.tid = some e ∧ e.idx = G.cnt e.tid := by
  obtain ⟨t, -, hn, -⟩ := ModelX.mem_availM_iff'.mp (hS.avail G e h)
  have het : e.tid = t := by
    unfold Program.nextEv at hn
    obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.mp hn
    rfl
  rw [het]
  exact ⟨hn, het ▸ R.idx_of_nextEv hn⟩

end Sched

end Mixed.Pf
