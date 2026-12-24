import Mazurkiewicz.Mixed.Proof.Model

/-!
# Mixed: the algorithm as a relation (Must's `Alg.lean` with memory)

Mirrors `Must/Alg.lean`, `Must/ExploreC.lean` (`prev`), `Must/AlgInv.lean`
(positions, `del`), with Trust's write revisit [Trust/Alg.lean:140-145].

* `Config`, `Config.Inv`: Must's (insertion order duplicate-free, listing the events, containing
  `po`; graph well-formed, an execution, consistent).
* `Tie`, `TieQ9`: Must's (Q9), over mixed graphs, with full mixed consistency `M.cons`.
* `RevCond tie H d e` (`RevCondX H d e`) with `X_d = (H|prev d e) \ {d}`:
  non-blocking receive: `rf d = ⊥`; ND: `nd d = min S`; blocking receive: `rf d = tie X_d d`;
  read of `x`: `mrf d = maxWrite X_d x`; write: no read of `prev d e` reads `d`, and `d` is
  `co`-max among the writes of `prev d e`; send (and block, error): no receive of `prev d e`
  reads `d` (Must's clause; vacuous for block and error).
* `del` (Must's `Deleted`), `revisitCfgS` (Must's `revisitCfg`), `revisitCfgW` (the write revisit:
  `K + w` immediately `co`-after `wp`, `mrf r := w`, order `filter (∉ D, ≠ w) ++ [w]`).
* `RevGuard tie H r e`: Must's guards; the target is a matching receive (send revisit) or a read
  of the write's location (write revisit).
* `StepX`: a non-revisit step (`NrAdd`, every non-write; `nrW`, a write at every valid `co`
  position), a send revisit, a write revisit (one successor per valid position `wp` of the kept
  graph), each kept iff consistent. `ReachX`: reachability.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-! ### Configurations -/

/-- A configuration: a graph and its insertion order. -/
structure Config (Q : Type) where
  /-- the graph -/
  G : Graph Q
  /-- the insertion order -/
  order : List (Ev Q)

namespace Config

/-- The initial configuration. -/
def init : Config Q := ⟨.empty, []⟩

/-- Add `e` at the end of the insertion order (a write `co`-last). -/
def add (c : Config Q) (e : Ev Q) (src : Option (Src Q)) (msrc : Option (MSrc Q))
    (out : Option Val) : Config Q :=
  ⟨c.G.add e src msrc out, c.order ++ [e]⟩

/-- Add the write `e` immediately `co`-after `wp`. -/
def addAt (c : Config Q) (e : Ev Q) (wp : MSrc Q) : Config Q := ⟨c.G.addAt e wp, c.order ++ [e]⟩

/-- The position of `e` in the insertion order. -/
def pos (c : Config Q) (e : Ev Q) : ℕ := c.order.idxOf e

open Classical in
/-- `Previous(H, d, e)` (Must's `prev`): the events inserted up to `d`, and the causal
predecessors of `e`. -/
noncomputable def prev (H : Config Q) (d e : Ev Q) : Finset (Ev Q) :=
  H.G.events.filter (fun q => H.pos q ≤ H.pos d ∨ H.G.porf q e)

/-- The context `X_d = (H|prev d e) \ {d}` of `RevisitCondition`. -/
noncomputable def ctx (H : Config Q) (d e : Ev Q) : Graph Q := (H.G.restrict (H.prev d e)).remove {d}

open Classical in
/-- `Deleted` (Must's `del`, Q15): the events inserted after `r`, other than `e`, that are not
causally before `e`. -/
noncomputable def del (H : Config Q) (r e : Ev Q) : Finset (Ev Q) :=
  H.G.events.filter (fun d => d ≠ e ∧ H.pos r < H.pos d ∧ ¬ H.G.porf d e)

end Config

/-- `Config.Inv` for `ModelX`. -/
structure Config.InvE (M : ModelX Q) (P : Program Q) (c : Config Q) : Prop where
  /-- no event is inserted twice -/
  nodup : c.order.Nodup
  /-- the insertion order lists exactly the events -/
  mem : ∀ e, e ∈ c.order ↔ e ∈ c.G.events
  /-- the insertion order contains `po` -/
  po : c.order.Pairwise (fun a b => ¬ c.G.po b a)
  /-- the graph is well-formed -/
  wf : c.G.Wf
  /-- the graph is an execution of `P` -/
  exec : P.Exec c.G
  /-- the graph is consistent -/
  cons : M.cons c.G

/-- The structural part of `Config.Inv`/`Config.InvE`: every field except consistency. This is
what the guard graph `c + e` of a revisit step satisfies without any consistency argument (under
atomicity `c + w` with `w` placed `co`-last need not be consistent). -/
structure Config.InvS (P : Program Q) (c : Config Q) : Prop where
  /-- no event is inserted twice -/
  nodup : c.order.Nodup
  /-- the insertion order lists exactly the events -/
  mem : ∀ e, e ∈ c.order ↔ e ∈ c.G.events
  /-- the insertion order contains `po` -/
  po : c.order.Pairwise (fun a b => ¬ c.G.po b a)
  /-- the graph is well-formed -/
  wf : c.G.Wf
  /-- the graph is an execution of `P` -/
  exec : P.Exec c.G

/-- The configuration invariant (Must's `Config.Inv`): `Config.InvE` for the model. -/
abbrev Config.Inv (M : Model Q) (P : Program Q) (c : Config Q) : Prop := c.InvE M.toModelX P

/-! ### Tie-breaks and the revisit condition -/

/-- A tie-break (Must's `Tie`, Q9). -/
abbrev Tie (Q : Type) := Graph Q → Ev Q → Option (Tid × ℕ)

/-- `TieQ9` for `ModelX`. -/
def TieQ9E (M : ModelX Q) (tie : Tie Q) : Prop :=
  (∀ X e id, X.Supp → tie X e = some id →
    ∃ s ∈ X.S, M.cons (X.add e (some (.snd s)) none none) ∧ (s.tid, s.idx) = id) ∧
  (∀ X e, X.Supp → (∃ s ∈ X.S, M.cons (X.add e (some (.snd s)) none none)) → (tie X e).isSome)

/-- Q9 for a model (Must's `TieQ9`): `TieQ9E` for the model. -/
abbrev TieQ9 (M : Model Q) (tie : Tie Q) : Prop := TieQ9E M.toModelX tie

/-- `RevCondX H d e`: the revisit condition of a deleted or revisited event `d`. -/
def RevCond (tie : Tie Q) (H : Config Q) (d e : Ev Q) : Prop :=
  if d.IsRecvNB then H.G.rf d = some .bot
  else if d.IsND then H.G.nd d = Must.minVal d.ndSet
  else if d.IsRecvB then
    ∃ s', H.G.rf d = some (.snd s') ∧ tie (H.ctx d e) d = some (s'.tid, s'.idx)
  else if d.IsRead then ∃ x, d.IsReadOf x ∧ H.G.mrf d = some ((H.ctx d e).maxWrite x)
  else if d.IsWrite then
    (∀ q ∈ H.prev d e, H.G.mrf q ≠ some (.w d)) ∧
      ∀ x, d.IsWriteOf x → ∀ y ∈ H.G.co x, y ∈ H.prev d e → y = d ∨ (H.G.co x).Before y d
  else ∀ q ∈ H.prev d e, q.IsRecv → H.G.rf q ≠ some (.snd d)

namespace Config

/-- The send revisit successor (Must's `revisitCfg`). -/
noncomputable def revisitCfgS (H : Config Q) (r s : Ev Q) : Config Q :=
  ⟨(H.G.remove (H.del r s)).setRF r (.snd s),
    H.order.filter (fun d => decide (d ∉ H.del r s ∧ d ≠ s)) ++ [s]⟩

/-- The write revisit successor: the kept graph `K = H \ (D ∪ {w})`, `w`
placed immediately `co`-after `wp`, `r` reading `w`. -/
noncomputable def revisitCfgW (H : Config Q) (r w : Ev Q) (wp : MSrc Q) : Config Q :=
  ⟨((H.G.remove (insert w (H.del r w))).addAt w wp).setMRF r (.w w),
    H.order.filter (fun d => decide (d ∉ H.del r w ∧ d ≠ w)) ++ [w]⟩

end Config

/-- The guards of a revisit of `r` by `e` (Must's `RevGuard`), on `H`. -/
structure RevGuard (tie : Tie Q) (H : Config Q) (r e : Ev Q) : Prop where
  /-- `r` is an event of `H` -/
  mem : r ∈ H.G.events
  /-- `r` is a receive matched by the send `e`, or a read of the location of the write `e` -/
  target : (r.IsRecv ∧ e.Matches r) ∨ ∃ x, r.IsReadOf x ∧ e.IsWriteOf x
  /-- `r` is not causally before `e` -/
  nporf : ¬ H.G.porf r e
  /-- `RevisitCondition(H, d, e)` for `d ∈ Deleted ∪ {r}` -/
  cond : ∀ d ∈ insert r (H.del r e), RevCond tie H d e
  /-- `RevisitCondition(H, e, e)` -/
  cond_s : RevCond tie H e e

/-- A valid `co` position for a write to `x` in `G`: `init`, or a write of `co x`. -/
def ValidPos (G : Graph Q) (x : Loc) : MSrc Q → Prop
  | .init => True
  | .w p => p ∈ G.co x

/-! ### The search for a scheduler given as a parameter

`NrAddN`, `StepN`, `ReachN` are `NrAddE`, `StepE`, `ReachE` with the scheduler `next` as a
parameter: `StepE` is `StepN` for `nextE`, and `StepX M` is `StepN` for `M.toX` and `M.nextP`.
`SchedSel` is the selection part of a scheduler contract: `next` picks an available event, has
none iff the graph is full, and picks a write satisfying `pend` (the writes that must go first)
when there is one. No order among the threads is assumed. It assumes no reachability,
completeness or uniqueness. -/

/-- `NrAdd` for the scheduler `next`. -/
def NrAddN (M : ModelX Q) (next : Graph Q → Option (Ev Q)) (G : Graph Q) (e : Ev Q)
    (src : Option (Src Q)) (msrc : Option (MSrc Q)) (out : Option Val) : Prop :=
  next G = some e ∧
    ((∃ v, e.IsND ∧ v ∈ e.ndSet ∧ src = none ∧ msrc = none ∧ out = some v) ∨
     (e.IsRecv ∧ msrc = none ∧ out = none ∧ (src = some .bot ∨ ∃ s ∈ G.S, src = some (.snd s)) ∧
        M.cons (G.add e src msrc out)) ∨
     (∃ x, e.IsReadOf x ∧ src = none ∧ out = none ∧
        (msrc = some .init ∨ ∃ w ∈ G.co x, msrc = some (.w w)) ∧ M.cons (G.add e src msrc out)) ∨
     (e.IsSend ∧ src = none ∧ msrc = none ∧ out = none ∧ M.cons (G.add e src msrc out)) ∨
     (e.IsLoc ∧ src = none ∧ msrc = none ∧ out = none))

/-- The step of the search for the scheduler `next`. -/
inductive StepN (M : ModelX Q) (tie : Tie Q) (next : Graph Q → Option (Ev Q)) :
    Config Q → Config Q → Prop
  /-- a non-revisit step of a non-write -/
  | nr {c : Config Q} {e : Ev Q} {src msrc out} :
      NrAddN M next c.G e src msrc out → StepN M tie next c (c.add e src msrc out)
  /-- a non-revisit step of a write, at a valid `co` position -/
  | nrW {c : Config Q} {e : Ev Q} {x : Loc} {wp : MSrc Q} :
      next c.G = some e → e.IsWriteOf x → ValidPos c.G x wp → M.cons (c.G.addAt e wp) →
      StepN M tie next c (c.addAt e wp)
  /-- a revisit by a send -/
  | revS {c : Config Q} {e r : Ev Q} :
      next c.G = some e → e.IsSend → RevGuard tie (c.add e none none none) r e →
      M.cons ((c.add e none none none).revisitCfgS r e).G →
      StepN M tie next c ((c.add e none none none).revisitCfgS r e)
  /-- a revisit by a write -/
  | revW {c : Config Q} {e r : Ev Q} {x : Loc} {wp : MSrc Q} :
      next c.G = some e → e.IsWriteOf x → RevGuard tie (c.add e none none none) r e →
      ValidPos ((c.add e none none none).G.remove
        (insert e ((c.add e none none none).del r e))) x wp →
      M.cons ((c.add e none none none).revisitCfgW r e wp).G →
      StepN M tie next c ((c.add e none none none).revisitCfgW r e wp)

/-- Reachability for the scheduler `next`. -/
def ReachN (M : ModelX Q) (tie : Tie Q) (next : Graph Q → Option (Ev Q)) (c : Config Q) : Prop :=
  ReflTransGen (StepN M tie next) Config.init c

/-- A non-revisit step adding a non-write `e = next(G)` (Must's `NrAdd` with reads): `NrAddN`
for the model and the scheduler `nextP`. -/
abbrev NrAdd (M : Model Q) (P : Program Q) (G : Graph Q) (e : Ev Q) (src : Option (Src Q))
    (msrc : Option (MSrc Q)) (out : Option Val) : Prop :=
  NrAddN M.toModelX (M.nextP P) G e src msrc out

/-- The algorithmic step of the mixed search: `StepN` for the model and the scheduler `nextP`. -/
abbrev StepX (M : Model Q) (tie : Tie Q) (P : Program Q) : Config Q → Config Q → Prop :=
  StepN M.toModelX tie (M.nextP P)

/-- Reachability from the empty configuration. -/
def ReachX (M : Model Q) (tie : Tie Q) (P : Program Q) (c : Config Q) : Prop :=
  ReflTransGen (StepX M tie P) Config.init c

/-! ### Positions, `del` (Must's `AlgInv.lean`) -/

namespace Config

variable {M : ModelX Q} {P : Program Q} {tie : Tie Q} {c H : Config Q} {r e : Ev Q}

theorem pos_inj {a b : Ev Q} (ha : a ∈ c.order) : c.pos a = c.pos b ↔ a = b :=
  List.idxOf_inj ha

theorem InvE.pos_lt (hc : c.InvE M P) {a b : Ev Q} (h : c.G.po a b) : c.pos a < c.pos b := by
  have ha : a ∈ c.order := (hc.mem a).mpr h.1
  have hb : b ∈ c.order := (hc.mem b).mpr h.2.1
  have hab : a ≠ b := by
    rintro rfl
    exact lt_irrefl _ h.2.2.2
  by_contra hle
  have hlt : c.pos b < c.pos a := by
    rcases Nat.lt_or_eq_of_le (not_lt.mp hle) with h' | h'
    · exact h'
    · exact absurd ((pos_inj hb).mp h').symm hab
  have hla := List.idxOf_lt_length_of_mem ha
  have hlb := List.idxOf_lt_length_of_mem hb
  have := List.pairwise_iff_getElem.mp hc.po _ _ hlb hla hlt
  rw [List.getElem_idxOf, List.getElem_idxOf] at this
  exact this h

theorem mem_del {d : Ev Q} :
    d ∈ H.del r e ↔ d ∈ H.G.events ∧ d ≠ e ∧ H.pos r < H.pos d ∧ ¬ H.G.porf d e := by
  classical
  unfold del
  rw [Finset.mem_filter]

theorem mem_prev {d x : Ev Q} :
    x ∈ H.prev d e ↔ x ∈ H.G.events ∧ (H.pos x ≤ H.pos d ∨ H.G.porf x e) := by
  classical
  unfold prev
  rw [Finset.mem_filter]

theorem mem_ctx {d x : Ev Q} : x ∈ (H.ctx d e).events ↔ x ∈ H.prev d e ∧ x ≠ d := by
  simp only [ctx, Graph.remove, restrict_events, Finset.mem_inter, Finset.mem_sdiff,
    Finset.mem_singleton, mem_prev]
  tauto

/-- The kept set is closed under `po`-predecessors (Must's `del_po`). -/
theorem del_po (hH : H.InvE M P) {a b : Ev Q} (hab : H.G.po a b) (hb : b ∉ H.del r e) :
    a ∉ H.del r e := by
  intro ha
  obtain ⟨-, has, hra, hna⟩ := mem_del.mp ha
  have hbs : b ≠ e := by
    rintro rfl
    exact hna (TransGen.single (Or.inl hab))
  have hnb : ¬ H.G.porf b e := fun h => hna (TransGen.head (Or.inl hab) h)
  have hrb : ¬ H.pos r < H.pos b := fun h => hb (mem_del.mpr ⟨hab.2.1, hbs, h, hnb⟩)
  have := hH.pos_lt hab
  omega

/-- Every `po`-successor of `r` other than `e` is deleted (Must's `po_del`). -/
theorem po_del (hH : H.InvE M P) (hnp : ¬ H.G.porf r e) {b : Ev Q} (hrb : H.G.po r b) :
    b ∈ H.del r e := by
  refine mem_del.mpr ⟨hrb.2.1, ?_, hH.pos_lt hrb, fun h => hnp (TransGen.head (Or.inl hrb) h)⟩
  rintro rfl
  exact hnp (TransGen.single (Or.inl hrb))

/-! ### The clauses of `RevCond` -/

theorem revCond_recvNB {d : Ev Q} (h : d.IsRecvNB) :
    RevCond tie H d e ↔ H.G.rf d = some .bot := by
  unfold RevCond; simp only [h, ↓reduceIte]

theorem revCond_nd {d : Ev Q} (h : d.IsND) :
    RevCond tie H d e ↔ H.G.nd d = Must.minVal d.ndSet := by
  have h1 : ¬ d.IsRecvNB := fun h' => h.not_isRecv h'.isRecv
  unfold RevCond; simp only [h1, h, ↓reduceIte]

theorem revCond_recvB {d : Ev Q} (h : d.IsRecvB) :
    RevCond tie H d e ↔ ∃ s', H.G.rf d = some (.snd s') ∧
      tie (H.ctx d e) d = some (s'.tid, s'.idx) := by
  have h1 : ¬ d.IsRecvNB := fun h' => Ev.not_isRecvB_of_isRecvNB h' h
  have h2 : ¬ d.IsND := fun h' => h'.not_isRecv h.isRecv
  unfold RevCond; simp only [h1, h2, h, ↓reduceIte]

theorem revCond_read {d : Ev Q} (h : d.IsRead) :
    RevCond tie H d e ↔ ∃ x, d.IsReadOf x ∧ H.G.mrf d = some ((H.ctx d e).maxWrite x) := by
  unfold RevCond
  simp only [h.not_isRecvNB, h.not_isND, h.not_isRecvB, h, ↓reduceIte]

theorem revCond_write {d : Ev Q} (h : d.IsWrite) :
    RevCond tie H d e ↔ (∀ q ∈ H.prev d e, H.G.mrf q ≠ some (.w d)) ∧
      ∀ x, d.IsWriteOf x → ∀ y ∈ H.G.co x, y ∈ H.prev d e → y = d ∨ (H.G.co x).Before y d := by
  unfold RevCond
  simp only [h.not_isRecvNB, h.not_isND, h.not_isRecvB, h.not_isRead, h, ↓reduceIte]

theorem revCond_other {d : Ev Q} (hR : ¬ d.IsRecv) (hN : ¬ d.IsND) (hRd : ¬ d.IsRead)
    (hW : ¬ d.IsWrite) :
    RevCond tie H d e ↔ ∀ q ∈ H.prev d e, q.IsRecv → H.G.rf q ≠ some (.snd d) := by
  have h1 : ¬ d.IsRecvNB := fun h => hR h.isRecv
  have h3 : ¬ d.IsRecvB := fun h => hR h.isRecv
  unfold RevCond; simp only [h1, hN, h3, hRd, hW, ↓reduceIte]

/-- `RevisitCondition` of a send: no receive of `Previous` reads it (Must's `RevCond.of_send`). -/
theorem RevCond.of_send {d : Ev Q} (h : RevCond tie H d e) (hd : d.IsSend) :
    ∀ q ∈ H.prev d e, q.IsRecv → H.G.rf q ≠ some (.snd d) :=
  (revCond_other hd.not_isRecv hd.not_isND (fun h' => h'.not_isSend hd)
    (fun h' => h'.not_isSend hd)).mp h

/-- `RevisitCondition` of a write: no read of `Previous` reads it. -/
theorem RevCond.of_write {d : Ev Q} (h : RevCond tie H d e) (hd : d.IsWrite) :
    ∀ q ∈ H.prev d e, H.G.mrf q ≠ some (.w d) :=
  ((revCond_write hd).mp h).1

/-- `RevisitCondition(H, s, s)` for an unread send (Must's `revCond_self`). -/
theorem revCond_self_send {s : Ev Q} (hS : s.IsSend) (hread : ∀ r', H.G.rf r' ≠ some (.snd s)) :
    RevCond tie H s s :=
  (revCond_other hS.not_isRecv hS.not_isND (fun h' => h'.not_isSend hS)
    (fun h' => h'.not_isSend hS)).mpr fun q _ _ => hread q

/-- In a duplicate-free list, every other element is before the last one. -/
theorem _root_.List.before_of_getLast? {l : List (Ev Q)} {w z : Ev Q} (hl : l.Nodup)
    (hw : l.getLast? = some w) (hz : z ∈ l) (hzw : z ≠ w) : l.Before z w := by
  obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.mp hw
  have hwl : w ∉ l' := fun h => (List.nodup_append.mp hl).2.2 w h w (List.mem_singleton_self w) rfl
  rw [List.before_append_singleton_iff hwl]
  right
  rw [List.mem_append, List.mem_singleton] at hz
  exact ⟨hz.resolve_right hzw, rfl⟩

/-- `RevisitCondition(H, w, w)` for an unread write placed `co`-last: it holds,
so Must's `cond_s` is vacuous for such a write. -/
theorem revCond_self_write {w : Ev Q} {x : Loc} (hW : w.IsWriteOf x) (hwf : H.G.Wf)
    (hread : ∀ r', H.G.mrf r' ≠ some (.w w)) (hlast : (H.G.co x).getLast? = some w) :
    RevCond tie H w w := by
  refine (revCond_write hW.isWrite).mpr ⟨fun q _ => hread q, fun y hy z hz _ => ?_⟩
  have hxy : x = y := hW.loc_eq hy
  subst hxy
  by_cases hzw : z = w
  · exact Or.inl hzw
  · exact Or.inr (List.before_of_getLast? (hwf.co_nodup x) hlast hz hzw)

end Config

end Mixed.Pf
