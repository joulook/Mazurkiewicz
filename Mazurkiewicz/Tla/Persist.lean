import Mazurkiewicz.Tla.Restrict

/-!
# Persistence, wake-up, and written cells

`tla-popl`, Definition 5.4 (race), Proposition 5.5 (persistence up to races),
Proposition 5.6 (wake-up) and Lemma 5.11 (written cells).

The two propositions compare the final state of a graph `G` with the final
state of its restriction to a set `D` of events. They use only that `G` is an
execution graph: neither consistency nor prefix-closedness of `D` is needed.
The forms for a prefix are `persist_of_isPrefix` and `wake_of_isPrefix`.
-/

noncomputable section

namespace Tla

variable {C V T : Type*}

/-- Definition 5.4: the token event `e` races with the action `a`. -/
def Races (e : TEv C V T) (a : Action C V T) : Prop :=
  ∃ c, c ∈ dom e.wr ∧ c ∈ dom a.rd ∪ dom a.wr

namespace Graph

variable {G : Graph C V T} {D : Finset (TEv C V T)}

/-- If every writer of a cell is in `D`, the restriction to `D` has the final
value of the graph at the cell. -/
theorem restrict_final_eq {c : C} (h : ∀ w ∈ G.co c, w ∈ D) :
    (G.restrict D).final c = G.final c := by
  classical
  have hco : (G.restrict D).co c = G.co c := by
    change (G.co c).filter (fun y => decide (y ∈ D)) = G.co c
    exact List.filter_eq_self.mpr fun y hy => by simpa using h y hy
  change (G.restrict D).srcVal c (lastSrc ((G.restrict D).co c)) = G.srcVal c (lastSrc (G.co c))
  rw [hco, srcVal_restrict]

/-- Proposition 5.5 (persistence up to races): an action at the final state of
the restriction to `D` is an action at the final state of the graph, if no
event outside `D` races with it. -/
theorem persist {M : System C V T} (hW : G.Wf) {a : Action C V T}
    (ha : M.IsAct (G.restrict D).final a) (hn : ∀ e ∈ G.E, e ∉ D → ¬ Races e a) :
    M.IsAct G.final a := by
  apply ha.congr
  intro c hc
  symm
  apply restrict_final_eq
  intro w hw
  obtain ⟨hwE, hwc⟩ := (hW.co_mem c w).mp hw
  by_contra hwD
  exact hn w hwE hwD ⟨c, hwc, hc⟩

/-- Proposition 5.5, for a prefix. -/
theorem persist_of_isPrefix {M : System C V T} {G' : Graph C V T} (hW : G.Wf)
    (hp : G'.IsPrefix G) {a : Action C V T} (ha : M.IsAct G'.final a)
    (hn : ∀ e ∈ G.E, e ∉ G'.E → ¬ Races e a) : M.IsAct G.final a := by
  obtain ⟨D, -, rfl⟩ := hp
  exact persist hW ha hn

/-- Proposition 5.6 (wake-up): if a token is refused at the final state of the
restriction to `D`, with refusal support `S`, and eligible at the final state
of the graph, then an event outside `D` writes a cell of `S`. -/
theorem wake {M : System C V T} (hW : G.Wf) {τ : T} {S : Set C}
    (hs : M.IsSupport τ (G.restrict D).final S) (he : M.Eligible τ G.final) :
    ∃ e ∈ G.E, e ∉ D ∧ ∃ c ∈ S, c ∈ dom e.wr := by
  by_contra hcon
  refine hs G.final (fun c hc => ?_) he
  symm
  apply restrict_final_eq
  intro w hw
  obtain ⟨hwE, hwc⟩ := (hW.co_mem c w).mp hw
  by_contra hwD
  exact hcon ⟨w, hwE, hwD, c, hc, hwc⟩

/-- Proposition 5.6, for a prefix. -/
theorem wake_of_isPrefix {M : System C V T} {G' : Graph C V T} (hW : G.Wf)
    (hp : G'.IsPrefix G) {τ : T} {S : Set C} (hs : M.IsSupport τ G'.final S)
    (he : M.Eligible τ G.final) : ∃ e ∈ G.E, e ∉ G'.E ∧ ∃ c ∈ S, c ∈ dom e.wr := by
  obtain ⟨D, -, rfl⟩ := hp
  exact wake hW hs he

/-! ### Lemma 5.11 -/

open Classical in
/-- In a linear extension, the events before an event are a prefix-closed set
that contains all its predecessors and not the event. -/
theorem IsLin.split {L₁ L₂ : List (TEv C V T)} {e : TEv C V T} (hL : G.IsLin (L₁ ++ e :: L₂)) :
    e ∈ G.E ∧ e ∉ L₁.toFinset ∧ ∀ x, G.base x e → x ∈ L₁.toFinset := by
  refine ⟨(hL.2.1 e).mp (by simp), ?_, ?_⟩
  · intro h
    have h1 : e ∈ L₁ := List.mem_toFinset.mp h
    exact (List.nodup_append.mp hL.1).2.2 e h1 e List.mem_cons_self rfl
  · intro x hx
    have hb := hL.2.2 x e hx
    have hb' : ((L₁ ++ [e]) ++ L₂).Before x e := by simpa using hb
    have hmem := mem_of_before_append hb' (by simp)
    rcases List.mem_append.mp hmem with h | h
    · exact List.mem_toFinset.mpr h
    · rw [List.mem_singleton] at h
      exact absurd hb (h ▸ List.Before.irrefl _ _)

/-- Lemma 5.11 (1): an event that reads and writes a cell reads it from its
immediate `co`-predecessor. -/
theorem Wf.rf_eq_pred (hW : G.Wf) (h1 : Maz.Acyclic G.base) {e : TEv C V T} (he : e ∈ G.E)
    {c : C} (hr : c ∈ dom e.rd) (hw : c ∈ dom e.wr) : G.rf e c = some (G.pred c e) := by
  classical
  obtain ⟨L, hL⟩ := hW.exists_isLin h1
  obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem ((hL.2.1 e).mpr he)
  obtain ⟨-, heD, hmin⟩ := hL.split
  obtain ⟨w, hrf⟩ := (hW.rf_dom e c).mpr ⟨he, hr⟩
  have h2 := restrict_last_of_rf hW hL.isDown heD hmin hrf
  have h3 := restrict_last_of_wr hW hL.isDown he heD hmin hw
  rw [hrf, ← h2, h3]

/-- The immediate predecessor of a writer is the last writer before it. -/
theorem Wf.pred_spec (hW : G.Wf) {c : C} {e : TEv C V T} (he : e ∈ G.co c) :
    ∃ l₁ l₂, G.co c = l₁ ++ e :: l₂ ∧ e ∉ l₁ ∧ G.pred c e = lastSrc l₁ := by
  classical
  obtain ⟨l₁, l₂, h⟩ := List.append_of_mem he
  have hnd := hW.co_nodup c
  rw [h] at hnd
  have he₁ : e ∉ l₁ := fun hm => (List.nodup_append.mp hnd).2.2 e hm e List.mem_cons_self rfl
  refine ⟨l₁, l₂, h, he₁, ?_⟩
  have hall : ∀ y ∈ l₁, decide (y ≠ e) = true := by
    intro y hy
    have : y ≠ e := fun heq => he₁ (heq ▸ hy)
    simp [this]
  unfold pred
  rw [h, takeWhile_append_of_all hall]
  simp

/-- `co_c` on sources: the initialization event is before every writer. -/
def srcCo (G : Graph C V T) (c : C) : Src C V T → Src C V T → Prop
  | .init, .ev w => w ∈ G.co c
  | .ev w, .ev w' => G.coRel c w w'
  | _, .init => False

/-- Lemma 5.11 (2), first claim: the immediate predecessor is `co`-before the
event. -/
theorem Wf.pred_srcCo (hW : G.Wf) {c : C} {e : TEv C V T} (he : e ∈ G.co c) :
    G.srcCo c (G.pred c e) (.ev e) := by
  classical
  obtain ⟨l₁, l₂, hco, he₁, hp⟩ := hW.pred_spec he
  rw [hp]
  by_cases hl : l₁ = []
  · subst hl
    exact he
  · have hlast : lastSrc l₁ = .ev (l₁.getLast hl) := by
      simp [lastSrc, List.getLast?_eq_some_getLast hl]
    rw [hlast]
    change (G.co c).Before (l₁.getLast hl) e
    rw [hco]
    exact before_append_of_mem_left (List.getLast_mem hl) he₁ List.mem_cons_self

/-- Lemma 5.11 (2), second claim: a writer other than the event that is
`co`-after the immediate predecessor is `co`-after the event. -/
theorem Wf.coRel_of_pred_srcCo (hW : G.Wf) {c : C} {e w : TEv C V T} (he : e ∈ G.co c)
    (hne : w ≠ e) (h : G.srcCo c (G.pred c e) (.ev w)) : G.coRel c e w := by
  classical
  obtain ⟨l₁, l₂, hco, he₁, hp⟩ := hW.pred_spec he
  rw [hp] at h
  change (G.co c).Before e w
  by_cases hl : l₁ = []
  · subst hl
    have hw : w ∈ G.co c := h
    rw [hco] at hw ⊢
    have hw' : w ∈ l₂ := by simpa [hne] using hw
    simpa using List.before_cons_self hw' (Ne.symm hne)
  · have hlast : lastSrc l₁ = .ev (l₁.getLast hl) := by
      simp [lastSrc, List.getLast?_eq_some_getLast hl]
    rw [hlast] at h
    have hb : (G.co c).Before (l₁.getLast hl) w := h
    have hnd := hW.co_nodup c
    rw [hco] at hb hnd ⊢
    have hw₁ : w ∉ l₁ := by
      intro hw₁
      exact List.not_before_getLast (List.nodup_append.mp hnd).1 hl w
        ((before_append_left_iff (List.getLast_mem hl) hw₁).mp hb)
    have hw₂ : w ∈ l₂ := by
      rcases List.mem_append.mp hb.2.1 with h' | h'
      · exact absurd h' hw₁
      · exact (List.mem_cons.mp h').resolve_left hne
    exact (before_append_right_iff he₁ hw₁).mpr (List.before_cons_self hw₂ (Ne.symm hne))

end Graph

end Tla
