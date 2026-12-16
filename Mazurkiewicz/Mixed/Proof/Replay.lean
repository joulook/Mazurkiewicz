import Mazurkiewicz.Mixed.Proof.Alg
import Mazurkiewicz.Must.Replay
import Mazurkiewicz.Trust.Optimal

/-!
# Mixed: canonical replay, `CanonX.cons`, replay from a restriction

Mirrors `Must/Replay.lean` (`Canon`, `CanonStep`, `Replay`, `Canon.cons`) and the first half of
`Must/ReplayRev.lean` (`exec_restrict`, `nextEv_restrict`, `replay_restrict_iff`,
`canonList_iff`, `before`).

* `Canon tie G e src msrc out` (Q10 (i) with memory): Must's choices, and a read reads
  `maxWrite` of its location (`ext_read`); a write has no choice: `add` places it
  `co`-last (`ext_write`).
* `CanonX.cons` (`Canon.cons`): a canonical addition to a consistent graph is consistent, for
  every model with the typed extension clauses.
* The `co` clause of the replay: adding `e` with its sources to `F|E`
  reproduces `F|(E ∪ {e})` iff `e` is `co`-after every write of its location in `E`
  (`restrict_add_self_iff`, `CoLast`). `CanonList` therefore carries `CoLast` for each listed
  event, and `replay_restrict_iff` is Must's with this conjunct.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph Config

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : ModelX Q} {P : Program Q} {tie : Tie Q}

/-! ### Canonical choices -/

/-- The canonical sources and outcome of `e` in `G` (Must's `Canon` with reads). -/
def Canon (tie : Tie Q) (G : Graph Q) (e : Ev Q) (src : Option (Src Q)) (msrc : Option (MSrc Q))
    (out : Option Val) : Prop :=
  if e.IsRecvB then
    ∃ s ∈ G.events, tie G e = some (s.tid, s.idx) ∧ src = some (.snd s) ∧ msrc = none ∧ out = none
  else if e.IsRecvNB then src = some .bot ∧ msrc = none ∧ out = none
  else if e.IsND then src = none ∧ msrc = none ∧ ∃ v, Must.minVal e.ndSet = some v ∧ out = some v
  else if e.IsRead then src = none ∧ (∃ x, e.IsReadOf x ∧ msrc = some (G.maxWrite x)) ∧ out = none
  else src = none ∧ msrc = none ∧ out = none

/-- Add the next event of its thread with its canonical choices. -/
def CanonStep (tie : Tie Q) (P : Program Q) (G : Graph Q) (e : Ev Q) (G' : Graph Q) : Prop :=
  P.nextEv G e.tid = some e ∧ ∃ src msrc out, Canon tie G e src msrc out ∧ G' = G.add e src msrc out

/-- Canonical replay of a supplied list (Must's `Replay`, Q10 (i)). -/
inductive Replay (tie : Tie Q) (P : Program Q) : Graph Q → List (Ev Q) → Graph Q → Prop
  | nil (G : Graph Q) : Replay tie P G [] G
  | cons {G G₁ G' : Graph Q} {e : Ev Q} {l : List (Ev Q)} :
      CanonStep tie P G e G₁ → Replay tie P G₁ l G' → Replay tie P G (e :: l) G'

variable {G G' : Graph Q} {e : Ev Q} {src : Option (Src Q)} {msrc : Option (MSrc Q)}
  {out : Option Val}

theorem Canon.recvB (h : Canon tie G e src msrc out) (hB : e.IsRecvB) :
    ∃ s ∈ G.events, tie G e = some (s.tid, s.idx) ∧ src = some (.snd s) ∧ msrc = none ∧
      out = none := by
  unfold Canon at h; simpa [hB] using h

theorem Canon.recvNB (h : Canon tie G e src msrc out) (hNB : e.IsRecvNB) :
    src = some .bot ∧ msrc = none ∧ out = none := by
  unfold Canon at h; simpa [hNB, Ev.not_isRecvB_of_isRecvNB hNB] using h

theorem Canon.nd (h : Canon tie G e src msrc out) (hN : e.IsND) :
    src = none ∧ msrc = none ∧ ∃ v, Must.minVal e.ndSet = some v ∧ out = some v := by
  have h1 : ¬ e.IsRecvB := fun h' => hN.not_isRecv h'.isRecv
  have h2 : ¬ e.IsRecvNB := fun h' => hN.not_isRecv h'.isRecv
  unfold Canon at h; simpa [h1, h2, hN] using h

theorem Canon.read (h : Canon tie G e src msrc out) (hR : e.IsRead) :
    src = none ∧ (∃ x, e.IsReadOf x ∧ msrc = some (G.maxWrite x)) ∧ out = none := by
  unfold Canon at h
  simpa [hR.not_isRecvB, hR.not_isRecvNB, hR.not_isND, hR] using h

theorem Canon.other (h : Canon tie G e src msrc out) (hR : ¬ e.IsRecv) (hN : ¬ e.IsND)
    (hRd : ¬ e.IsRead) : src = none ∧ msrc = none ∧ out = none := by
  have h1 : ¬ e.IsRecvB := fun h' => hR h'.isRecv
  have h2 : ¬ e.IsRecvNB := fun h' => hR h'.isRecv
  unfold Canon at h; simpa [h1, h2, hN, hRd] using h

theorem Canon.intro
    (hB : e.IsRecvB → ∃ s ∈ G.events, tie G e = some (s.tid, s.idx) ∧ src = some (.snd s) ∧
      msrc = none ∧ out = none)
    (hNB : e.IsRecvNB → src = some .bot ∧ msrc = none ∧ out = none)
    (hN : e.IsND → src = none ∧ msrc = none ∧ ∃ v, Must.minVal e.ndSet = some v ∧ out = some v)
    (hRd : e.IsRead → src = none ∧ (∃ x, e.IsReadOf x ∧ msrc = some (G.maxWrite x)) ∧ out = none)
    (hO : ¬ e.IsRecv → ¬ e.IsND → ¬ e.IsRead → src = none ∧ msrc = none ∧ out = none) :
    Canon tie G e src msrc out := by
  unfold Canon
  split_ifs with h1 h2 h3 h4
  · exact hB h1
  · exact hNB h2
  · exact hN h3
  · exact hRd h4
  · refine hO (fun hR => ?_) h3 h4
    rcases hR.recvB_or_recvNB with h | h
    · exact h1 h
    · exact h2 h

/-- The send chosen by a tie-break with Q9 (Must's `TieQ9E.send_mem`). -/
theorem TieQ9E.send_mem (hT : TieQ9E M tie) (hG : G.Wf) {s : Ev Q} (hs : s ∈ G.events)
    (ht : tie G e = some (s.tid, s.idx)) :
    s ∈ G.S ∧ M.cons (G.add e (some (.snd s)) none none) := by
  obtain ⟨s', hs', hc, hid⟩ := hT.1 G e _ hG.supp ht
  rw [Prod.mk.injEq] at hid
  have := hG.idx_inj s' ((Graph.mem_S _).mp hs').1 s hs hid.1 hid.2
  subst this
  exact ⟨hs', hc⟩

/-- `CanonX.cons` (Axiom 2 with Q9, the typed extension clauses): adding the next event of a
thread with its canonical choices to a consistent graph gives a consistent graph. -/
theorem Canon.cons {M : Model Q} (hT : TieQ9 M tie) (hG : M.cons G) (hidx : e.idx = G.cnt e.tid)
    (h : Canon tie G e src msrc out) : M.cons (G.add e src msrc out) := by
  have hGw := M.wf _ hG
  rcases e.cases_kind with hR | hS | hN | hL | hRd | hW
  · rcases hR.recvB_or_recvNB with hB | hNB
    · obtain ⟨s, hs, ht, rfl, rfl, rfl⟩ := h.recvB hB
      exact (TieQ9E.send_mem hT hGw hs ht).2
    · obtain ⟨rfl, rfl, rfl⟩ := h.recvNB hNB
      exact M.ext_bot G e hG hidx hNB
  · obtain ⟨rfl, rfl, rfl⟩ := h.other hS.not_isRecv hS.not_isND (fun h' => h'.not_isSend hS)
    exact M.ext_send G e hG hidx hS
  · obtain ⟨rfl, rfl, v, hv, rfl⟩ := h.nd hN
    exact M.ext_nd G e v hG hidx hN (Must.minVal_mem hv)
  · obtain ⟨rfl, rfl, rfl⟩ := h.other hL.not_isRecv hL.not_isND (fun h' => h'.not_isLoc hL)
    exact M.ext_loc G e hG hidx hL
  · obtain ⟨rfl, ⟨x, hx, rfl⟩, rfl⟩ := h.read hRd
    exact M.ext_read G e x hG hidx hx
  · obtain ⟨rfl, rfl, rfl⟩ := h.other hW.not_isRecv hW.not_isND hW.not_isRead
    obtain ⟨x, hx⟩ := hW.exists_loc
    exact M.ext_write G e x hG hidx hx

/-- The canonical choices are unique in a well-formed graph (Must's `Canon.unique`). -/
theorem Canon.unique (hG : G.Wf) {src' : Option (Src Q)} {msrc' : Option (MSrc Q)}
    {out' : Option Val} (h : Canon tie G e src msrc out) (h' : Canon tie G e src' msrc' out') :
    src = src' ∧ msrc = msrc' ∧ out = out' := by
  rcases e.cases_kind with hR | hS | hN | hL | hRd | hW
  · rcases hR.recvB_or_recvNB with hB | hNB
    · obtain ⟨s, hs, ht, rfl, rfl, rfl⟩ := h.recvB hB
      obtain ⟨s', hs', ht', rfl, rfl, rfl⟩ := h'.recvB hB
      rw [ht, Option.some.injEq, Prod.mk.injEq] at ht'
      rw [hG.idx_inj s hs s' hs' ht'.1 ht'.2]
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl, rfl⟩ := h.recvNB hNB
      obtain ⟨rfl, rfl, rfl⟩ := h'.recvNB hNB
      exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h.other hS.not_isRecv hS.not_isND (fun h'' => h''.not_isSend hS)
    obtain ⟨rfl, rfl, rfl⟩ := h'.other hS.not_isRecv hS.not_isND (fun h'' => h''.not_isSend hS)
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, v, hv, rfl⟩ := h.nd hN
    obtain ⟨rfl, rfl, v', hv', rfl⟩ := h'.nd hN
    rw [hv] at hv'
    exact ⟨rfl, rfl, hv'⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h.other hL.not_isRecv hL.not_isND (fun h'' => h''.not_isLoc hL)
    obtain ⟨rfl, rfl, rfl⟩ := h'.other hL.not_isRecv hL.not_isND (fun h'' => h''.not_isLoc hL)
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, ⟨x, hx, rfl⟩, rfl⟩ := h.read hRd
    obtain ⟨rfl, ⟨y, hy, rfl⟩, rfl⟩ := h'.read hRd
    rw [hx.loc_eq hy]
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h.other hW.not_isRecv hW.not_isND hW.not_isRead
    obtain ⟨rfl, rfl, rfl⟩ := h'.other hW.not_isRecv hW.not_isND hW.not_isRead
    exact ⟨rfl, rfl, rfl⟩

/-! ### Restrictions of executions -/

/-- Must's `Program.exec_restrict`. -/
theorem Program.exec_restrict {F : Graph Q} (hE : P.Exec F) {E : Finset (Ev Q)}
    (hpo : ∀ a b, F.po a b → b ∈ E → a ∈ E) : P.Exec (F.restrict E) := by
  refine P.exec_of_agree hE fun x hx => ?_
  obtain ⟨hxF, hxE⟩ := Finset.mem_inter.mp hx
  refine ⟨hxF, fun y h1 h2 => ⟨?_, fun hy => ?_⟩⟩
  · rw [restrict_events, Finset.mem_inter]
    exact ⟨fun hy => ⟨hy, hpo y x ⟨hy, hxF, h1, h2⟩ hxE⟩, fun h => h.1⟩
  · have hyE := hpo y x ⟨hy, hxF, h1, h2⟩ hxE
    simp [hyE]

/-- Must's `Graph.Wf.card_below`. -/
theorem Graph.Wf.card_below {F : Graph Q} (hF : F.Wf) {e : Ev Q} (he : e ∈ F.events) :
    (F.events.filter (fun x => x.tid = e.tid ∧ x.idx < e.idx)).card = e.idx := by
  have hinj : Set.InjOn Ev.idx
      (↑(F.events.filter (fun x => x.tid = e.tid ∧ x.idx < e.idx)) : Set (Ev Q)) := by
    intro x hx y hy hxy
    rw [Finset.coe_filter] at hx hy
    exact hF.idx_inj x hx.1 y hy.1 (hx.2.1.trans hy.2.1.symm) hxy
  have him : (F.events.filter (fun x => x.tid = e.tid ∧ x.idx < e.idx)).image Ev.idx =
      Finset.range e.idx := by
    ext j
    rw [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2.2
    · intro hj
      obtain ⟨y, hy, hyt, hyi⟩ := hF.idx_contig e he j hj
      exact ⟨y, Finset.mem_filter.mpr ⟨hy, hyt, hyi ▸ hj⟩, hyi⟩
  rw [← Finset.card_image_of_injOn hinj, him, Finset.card_range]

/-- Must's `nextEv_restrict`. -/
theorem nextEv_restrict {F : Graph Q} (hF : F.Wf) (hE : P.Exec F) {E : Finset (Ev Q)}
    {e : Ev Q} (he : e ∈ F.events) (heE : e ∉ E) (hpre : ∀ a, F.po a e → a ∈ E)
    (hsuc : ∀ b ∈ E, ¬ F.po e b) : P.nextEv (F.restrict E) e.tid = some e := by
  have hmem : ∀ x, x.tid = e.tid → (x ∈ F.events ∩ E ↔ x ∈ F.events ∧ x.idx < e.idx) := by
    intro x hxt
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨hx, hxE⟩
      refine ⟨hx, ?_⟩
      rcases lt_trichotomy x.idx e.idx with h | h | h
      · exact h
      · exact absurd (hF.idx_inj x hx e he hxt h ▸ hxE) heE
      · exact absurd ⟨he, hx, hxt.symm, h⟩ (hsuc x hxE)
    · rintro ⟨hx, hlt⟩
      exact ⟨hx, hpre x ⟨hx, he, hxt, hlt⟩⟩
  have hcnt : (F.restrict E).cnt e.tid = e.idx := by
    rw [← hF.card_below he]
    unfold Graph.cnt
    congr 1
    ext x
    simp only [Finset.mem_filter, restrict_events]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨((hmem x h2).mp h1).1, h2, ((hmem x h2).mp h1).2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨(hmem x h2).mpr ⟨h1, h3⟩, h2⟩
  have htr : (F.restrict E).trace P.init e.tid = F.traceBefore P.init e.tid e.idx := by
    unfold trace
    rw [hcnt]
    refine traceBefore_congr fun j hj => retAt_congr (fun y h1 h2 => ?_) (fun y hy h1 h2 => ?_)
    · rw [restrict_events, hmem y h1, h2]
      exact ⟨fun h => h.1, fun h => ⟨h, hj⟩⟩
    · have hyE := (Finset.mem_inter.mp hy).2
      simp [hyE]
  unfold Program.nextEv
  rw [htr, hE e he, hcnt]
  rfl

/-! ### The coherence clause of a replay step -/

/-- `e` is `co`-after every write of its location in `E` (the canonical, `co`-last, placement
reproduces `F`). Vacuous for a non-write. -/
def CoLast (F : Graph Q) (E : Finset (Ev Q)) (e : Ev Q) : Prop :=
  ∀ x, e.IsWriteOf x → ∀ y ∈ F.co x, y ∈ E → (F.co x).Before y e

/-- The list lemma behind `CoLast`. The reverse direction is Trust's
`List.filter_eq_filter_append_singleton`. -/
theorem filter_insert_eq_iff {E : Finset (Ev Q)} {e : Ev Q} (heE : e ∉ E) (l : List (Ev Q))
    (hnd : l.Nodup) (hel : e ∈ l) :
    l.filter (fun y => decide (y ∈ insert e E)) = l.filter (fun y => decide (y ∈ E)) ++ [e] ↔
      ∀ y ∈ l, y ∈ E → l.Before y e := by
  constructor
  · intro h y hy hyE
    have heF : e ∉ l.filter (fun y => decide (y ∈ E)) := fun h' => heE (by simpa using (List.mem_filter.mp h').2)
    have hb : (l.filter (fun y => decide (y ∈ insert e E))).Before y e := by
      rw [h, List.before_append_singleton_iff heF]
      exact Or.inr ⟨List.mem_filter.mpr ⟨hy, by simpa using hyE⟩, rfl⟩
    exact (List.before_filter_iff.mp hb).1
  · intro h
    exact List.filter_eq_filter_append_singleton hnd hel
      (fun b hb hp => h b hb (by simpa using hp))
      (fun b _ => by simp [Finset.mem_insert, or_comm])

/-- Adding an event of `F` with its sources and outcome to `F|E` gives `F|(E ∪ {e})` iff
`CoLast F E e` (Must's `restrict_add_self`, which has no `co` clause). -/
theorem restrict_add_self_iff {F : Graph Q} (hF : F.Wf) {E : Finset (Ev Q)} {e : Ev Q}
    (he : e ∈ F.events) (heE : e ∉ E) :
    (F.restrict E).add e (F.rf e) (F.mrf e) (F.nd e) = F.restrict (insert e E) ↔ CoLast F E e := by
  have hrest : ∀ x, ¬ e.IsWriteOf x → (F.co x).filter (fun y => decide (y ∈ insert e E)) =
      (F.co x).filter (fun y => decide (y ∈ E)) := fun x hx =>
    List.filter_congr fun y hy => by
      have : y ≠ e := fun h => hx (h ▸ ((hF.co_mem x y).mp hy).2)
      simp [this]
  constructor
  · intro h x hx y hy hyE
    have hco := congrArg (fun G => G.co x) h
    simp only [add_co, if_pos hx, restrict_co] at hco
    have hel : e ∈ F.co x := (hF.co_mem x e).mpr ⟨he, hx⟩
    exact (filter_insert_eq_iff heE _ (hF.co_nodup x) hel).mp hco.symm y hy hyE
  · intro h
    apply Graph.ext
    · ext x
      simp only [add_events, restrict_events, Finset.mem_insert, Finset.mem_inter]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨he, Or.inl rfl⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, rfl | h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · funext x; by_cases hx : x = e
      · subst hx; simp
      · simp [hx]
    · funext x; by_cases hx : x = e
      · subst hx; simp
      · simp [hx]
    · funext x; by_cases hx : x = e
      · subst hx; simp
      · simp [hx]
    · funext x
      simp only [add_co, restrict_co]
      split_ifs with hx
      · have hel : e ∈ F.co x := (hF.co_mem x e).mpr ⟨he, hx⟩
        exact ((filter_insert_eq_iff heE _ (hF.co_nodup x) hel).mpr (h x hx)).symm
      · exact (hrest x hx).symm

/-! ### Replay from a restriction -/

/-- Every listed event has its sources and outcome of `F` as canonical choice at its turn, and
is `co`-last among the writes of its location added so far (Must's `CanonList` with `CoLast`). -/
def CanonList (tie : Tie Q) (F : Graph Q) : Finset (Ev Q) → List (Ev Q) → Prop
  | _, [] => True
  | E, e :: l => (Canon tie (F.restrict E) e (F.rf e) (F.mrf e) (F.nd e) ∧ CoLast F E e) ∧
      CanonList tie F (insert e E) l

/-- The events listed before `e` in `l` (Must's `before`, over mixed events). -/
def before (l : List (Ev Q)) (e : Ev Q) : Finset (Ev Q) :=
  (l.takeWhile (fun x => decide (x ≠ e))).toFinset

/-- A replay leaves the components of an event not in the list unchanged, and only appends to
the coherence lists. -/
theorem Replay.frame {G G' : Graph Q} {l : List (Ev Q)} (h : Replay tie P G l G') :
    (∀ x, x ∉ l → G'.rf x = G.rf x ∧ G'.mrf x = G.mrf x ∧ G'.nd x = G.nd x) ∧
      ∀ y, ∃ t, G'.co y = G.co y ++ t ∧ ∀ z ∈ t, z ∈ l := by
  induction h with
  | nil => exact ⟨fun _ _ => ⟨rfl, rfl, rfl⟩, fun y => ⟨[], by simp, by simp⟩⟩
  | @cons G G₁ G' e l hs _ ih =>
    obtain ⟨-, src, msrc, out, -, rfl⟩ := hs
    refine ⟨fun x hx => ?_, fun y => ?_⟩
    · have hxe : x ≠ e := fun h => hx (h ▸ List.mem_cons_self)
      obtain ⟨h1, h2, h3⟩ := ih.1 x (fun h => hx (List.mem_cons_of_mem _ h))
      rw [h1, h2, h3]
      simp [Function.update_of_ne hxe]
    · obtain ⟨t, ht, htl⟩ := ih.2 y
      rw [ht, add_co]
      split_ifs
      · exact ⟨[e] ++ t, by simp, fun z hz => by
          rcases List.mem_append.mp hz with hz | hz
          · rw [List.mem_singleton] at hz; exact hz ▸ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (htl z hz)⟩
      · exact ⟨t, rfl, fun z hz => List.mem_cons_of_mem _ (htl z hz)⟩

/-- Replay from a restriction (Must's `replay_restrict_iff` with the `co` clause). -/
theorem replay_restrict_iff {F : Graph Q} (hF : F.Wf) (hE : P.Exec F) :
    ∀ (l : List (Ev Q)) (E : Finset (Ev Q)), l.Nodup → (∀ e ∈ l, e ∈ F.events ∧ e ∉ E) →
      l.Pairwise (fun a b => ¬ F.po b a) → (∀ e ∈ l, ∀ a, F.po a e → a ∈ E ∨ a ∈ l) →
      (∀ b ∈ E, ∀ a ∈ l, ¬ F.po a b) →
      (Replay tie P (F.restrict E) l (F.restrict (E ∪ l.toFinset)) ↔ CanonList tie F E l)
  | [], E, _, _, _, _, _ => by
    simp only [List.toFinset_nil, Finset.union_empty, CanonList, iff_true]
    exact .nil _
  | e :: l, E, hnd, hmem, hpw, hpre, hsuc => by
    obtain ⟨heF, heE⟩ := hmem e List.mem_cons_self
    have hel : e ∉ l := (List.nodup_cons.mp hnd).1
    have hset : E ∪ (e :: l).toFinset = insert e E ∪ l.toFinset := by
      ext x
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
      tauto
    have ih := replay_restrict_iff hF hE l (insert e E) (List.nodup_cons.mp hnd).2
      (fun x hx => ⟨(hmem x (List.mem_cons_of_mem _ hx)).1, by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => hel (h ▸ hx), (hmem x (List.mem_cons_of_mem _ hx)).2⟩⟩)
      (List.pairwise_cons.mp hpw).2
      (fun x hx a ha => by
        rcases hpre x (List.mem_cons_of_mem _ hx) a ha with h | h
        · exact Or.inl (Finset.mem_insert_of_mem h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr h)
      (fun b hb a ha hab => by
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact (List.pairwise_cons.mp hpw).1 a ha hab
        · exact hsuc b hb a (List.mem_cons_of_mem _ ha) hab)
    have hpre' : ∀ a, F.po a e → a ∈ E := by
      intro a ha
      rcases hpre e List.mem_cons_self a ha with h | h
      · exact h
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd ha.2.2.2 (lt_irrefl _)
        · exact absurd ha ((List.pairwise_cons.mp hpw).1 a h)
    have hn : P.nextEv (F.restrict E) e.tid = some e :=
      nextEv_restrict hF hE heF heE hpre' (fun b hb => hsuc b hb e List.mem_cons_self)
    have hlE : ∀ z ∈ l, z ∉ insert e E := fun z hz h => by
      rcases Finset.mem_insert.mp h with rfl | h
      · exact hel hz
      · exact (hmem z (List.mem_cons_of_mem _ hz)).2 h
    rw [hset, CanonList, ← ih]
    constructor
    · intro h
      cases h with
      | cons hs hr =>
        obtain ⟨-, src, msrc, out, hc, rfl⟩ := hs
        obtain ⟨hfr, hfco⟩ := hr.frame
        obtain ⟨h1, h2, h3⟩ := hfr e hel
        have he1 : F.rf e = src := by
          have : (F.restrict (insert e E ∪ l.toFinset)).rf e = F.rf e := by simp
          rw [← this, h1]; simp
        have he2 : F.mrf e = msrc := by
          have : (F.restrict (insert e E ∪ l.toFinset)).mrf e = F.mrf e := by simp
          rw [← this, h2]; simp
        have he3 : F.nd e = out := by
          have : (F.restrict (insert e E ∪ l.toFinset)).nd e = F.nd e := by simp
          rw [← this, h3]; simp
        subst he1 he2 he3
        -- the coherence clause: the replay only appends events of `l`
        have hco : CoLast F E e := by
          intro x hx y hy hyE
          obtain ⟨t, ht, htl⟩ := hfco x
          have hfilt := congrArg (List.filter (fun z => decide (z ∈ insert e E))) ht
          simp only [restrict_co, add_co, if_pos hx, List.filter_append] at hfilt
          have e1 : ((F.co x).filter (fun z => decide (z ∈ insert e E ∪ l.toFinset))).filter
              (fun z => decide (z ∈ insert e E)) = (F.co x).filter (fun z => decide (z ∈ insert e E)) := by
            rw [List.filter_filter]
            refine List.filter_congr fun z _ => ?_
            by_cases hz : z ∈ insert e E
            · simp only [hz, decide_true, Bool.true_and, decide_eq_true_eq]
              exact Finset.mem_union_left _ hz
            · simp [hz]
          have e2 : ((F.co x).filter (fun z => decide (z ∈ E))).filter
              (fun z => decide (z ∈ insert e E)) = (F.co x).filter (fun z => decide (z ∈ E)) :=
            List.filter_eq_self.mpr (fun z hz => by
              have := (List.mem_filter.mp hz).2
              simp only [decide_eq_true_eq] at this
              simp [this])
          have e3 : t.filter (fun z => decide (z ∈ insert e E)) = [] :=
            List.filter_eq_nil_iff.mpr (fun z hz hz' => hlE z (htl z hz) (by simpa using hz'))
          rw [e1, e2, e3, List.append_nil, List.filter_singleton] at hfilt
          simp only [Finset.mem_insert_self, decide_true, cond_true] at hfilt
          have hel' : e ∈ F.co x := (hF.co_mem x e).mpr ⟨heF, hx⟩
          exact (filter_insert_eq_iff heE _ (hF.co_nodup x) hel').mp hfilt y hy hyE
        rw [(restrict_add_self_iff hF heF heE).mpr hco] at hr
        exact ⟨⟨hc, hco⟩, hr⟩
    · rintro ⟨⟨hc, hco⟩, hr⟩
      refine .cons ⟨hn, F.rf e, F.mrf e, F.nd e, hc, ((restrict_add_self_iff hF heF heE).mpr hco).symm⟩ hr

theorem before_cons_self (l : List (Ev Q)) (e : Ev Q) : before (e :: l) e = ∅ := by
  simp [before]

theorem before_cons_of_ne {l : List (Ev Q)} {a e : Ev Q} (h : a ≠ e) :
    before (a :: l) e = insert a (before l e) := by
  unfold before
  rw [List.takeWhile_cons_of_pos (by simpa using h), List.toFinset_cons]

/-- `CanonList` per listed event (Must's `canonList_iff`). -/
theorem canonList_iff {F : Graph Q} :
    ∀ (l : List (Ev Q)) (E : Finset (Ev Q)), l.Nodup →
      (CanonList tie F E l ↔
        ∀ e ∈ l, Canon tie (F.restrict (E ∪ before l e)) e (F.rf e) (F.mrf e) (F.nd e) ∧
          CoLast F (E ∪ before l e) e)
  | [], E, _ => by simp [CanonList]
  | a :: l, E, hnd => by
    have hal : a ∉ l := (List.nodup_cons.mp hnd).1
    rw [CanonList, canonList_iff l (insert a E) (List.nodup_cons.mp hnd).2, List.forall_mem_cons,
      before_cons_self, Finset.union_empty]
    refine and_congr Iff.rfl (forall₂_congr fun x hx => ?_)
    have hax : a ≠ x := fun h => hal (h ▸ hx)
    rw [before_cons_of_ne hax, Finset.union_insert, Finset.insert_union]

/-- Must's `mem_before_filter`. -/
theorem mem_before_filter (p : Ev Q → Bool) :
    ∀ (L : List (Ev Q)) {d x : Ev Q}, d ∈ L → p d = true →
      (x ∈ before (L.filter p) d ↔ x ∈ L ∧ p x = true ∧ L.idxOf x < L.idxOf d)
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | a :: L, d, x, hd, hpd => by
    by_cases had : a = d
    · subst had
      simp [List.filter_cons_of_pos hpd, before_cons_self]
    · have hdL : d ∈ L := (List.mem_cons.mp hd).resolve_left (Ne.symm had)
      have ih := mem_before_filter p L (x := x) hdL hpd
      rw [List.idxOf_cons_ne L had]
      by_cases hpa : p a = true
      · rw [List.filter_cons_of_pos hpa, before_cons_of_ne had, Finset.mem_insert, ih]
        by_cases hxa : x = a
        · subst hxa; simp [hpa]
        · rw [List.idxOf_cons_ne L (Ne.symm hxa)]; simp [hxa]
      · rw [List.filter_cons_of_neg hpa, ih]
        by_cases hxa : x = a
        · subst hxa; simp [hpa]
        · rw [List.idxOf_cons_ne L (Ne.symm hxa)]; simp [hxa]

end Mixed.Pf
