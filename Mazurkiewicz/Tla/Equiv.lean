import Mazurkiewicz.Tla.Replay
import Mazurkiewicz.Tla.LinExt

/-!
# Graphs are classes of runs

`tla-popl`, Section 4.3: independence of actions (Definition 4.6), dependent
events are ordered (Lemma 4.7), and the equivalence theorem (Theorem 4.8):
the runs with the graph of a run `σ` are the words that are obtained from `σ`
by exchanges of adjacent independent actions, and they are the linear
extensions of the graph read as words of actions.

The file also proves the two remaining claims of Proposition 4.2: the events
of the graph of a word, in the order of their addition, are a linear
extension (`gr_isLin`), and the graph of an initial part of a run is a prefix
(`isPrefix_gr_append`).

`Graph.IsLin` is stated with the union `base` of the four relations. The
bridges `Wf.isLin_iff_linExt_base` and `Wf.isLin_iff_linExt` relate it to the
list predicate `LinExt` of `LinExt.lean`, for `base` and for `hb`.
-/

noncomputable section

namespace Tla

variable {C V T : Type*}

open Relation

/-- For a list without repetition, a relation holds pairwise iff it holds for
every two elements in the order of their positions. -/
theorem pairwise_iff_before {α : Type*} [DecidableEq α] {R : α → α → Prop} {l : List α}
    (hl : l.Nodup) : l.Pairwise R ↔ ∀ a b, l.Before a b → R a b := by
  induction l with
  | nil =>
    refine ⟨fun _ a b hab => ?_, fun _ => List.Pairwise.nil⟩
    exact absurd hab.1 (by simp)
  | cons c l ih =>
    have hc : c ∉ l := (List.nodup_cons.mp hl).1
    have hl' : l.Nodup := (List.nodup_cons.mp hl).2
    rw [List.pairwise_cons, ih hl']
    constructor
    · rintro ⟨h1, h2⟩ a b hab
      rcases (List.before_cons_iff_of_notMem hc).mp hab with ⟨ha, hb⟩ | h
      · exact ha ▸ h1 b hb
      · exact h2 a b h
    · intro h
      exact ⟨fun b hb => h c b ((List.before_cons_iff_of_notMem hc).mpr (Or.inl ⟨rfl, hb⟩)),
        fun a b hab => h a b ((List.before_cons_iff_of_notMem hc).mpr (Or.inr hab))⟩

/-- A chain of exchanges permutes the list. -/
theorem swaps_perm {α : Type*} {r : α → α → Prop} {u v : List α}
    (h : ReflTransGen (Swap r) u v) : u.Perm v := by
  induction h with
  | refl => exact List.Perm.refl _
  | tail _ hs ih => exact ih.trans hs.perm

/-! ### Independence (Definition 4.6) -/

/-- Two actions are independent: different tokens, and neither writes a cell
that the other reads or writes. -/
def Action.Indep (a a' : Action C V T) : Prop :=
  a.tok ≠ a'.tok ∧ (∀ c, c ∈ dom a.wr → c ∉ dom a'.rd ∧ c ∉ dom a'.wr) ∧
    ∀ c, c ∈ dom a'.wr → c ∉ dom a.rd ∧ c ∉ dom a.wr

theorem Action.Indep.symm {a a' : Action C V T} (h : a.Indep a') : a'.Indep a :=
  ⟨fun e => h.1 e.symm, h.2.2, h.2.1⟩

/-- One exchange of two adjacent independent actions. -/
def ActSwap (u u' : List (Action C V T)) : Prop :=
  ∃ l₁ l₂ a b, u = l₁ ++ a :: b :: l₂ ∧ u' = l₁ ++ b :: a :: l₂ ∧ a.Indep b

/-- Swap-equivalence: finitely many exchanges of adjacent independent actions. -/
def SwapEq : List (Action C V T) → List (Action C V T) → Prop := ReflTransGen ActSwap

theorem ActSwap.symm {u u' : List (Action C V T)} (h : ActSwap u u') : ActSwap u' u := by
  obtain ⟨l₁, l₂, a, b, h1, h2, hab⟩ := h
  exact ⟨l₁, l₂, b, a, h2, h1, hab.symm⟩

theorem SwapEq.symm {u u' : List (Action C V T)} (h : SwapEq u u') : SwapEq u' u := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hs ih => exact ReflTransGen.head hs.symm ih

namespace Graph

variable {G : Graph C V T}

/-! ### Independent and dependent events -/

/-- No pair of the four relations joins two events with independent actions. -/
theorem Wf.not_base_of_indep (hW : G.Wf) {e e' : TEv C V T} (h : e.act.Indep e'.act) :
    ¬ G.base e e' := by
  classical
  rintro (hpo | ⟨c, hrf | hco | hfr⟩)
  · exact h.1 hpo.2.2.1
  · have hrf' : G.rf e' c = some (.ev e) := hrf
    exact (h.2.1 c (hW.rf_src e' c e hrf').2).1 ((hW.rf_dom e' c).mp ⟨_, hrf'⟩).2
  · have hco' : (G.co c).Before e e' := hco
    exact (h.2.1 c ((hW.co_mem c e).mp hco'.1).2).2 ((hW.co_mem c e').mp hco'.2.1).2
  · obtain ⟨-, hmem, hrf⟩ := hfr
    have hr : c ∈ dom e.rd := by
      rcases hrf with h0 | ⟨w₀, h0, -⟩
      · exact ((hW.rf_dom e c).mp ⟨_, h0⟩).2
      · exact ((hW.rf_dom e c).mp ⟨_, h0⟩).2
    exact (h.2.2 c ((hW.co_mem c e').mp hmem).2).1 hr

/-- An event that reads a cell and another event that writes it are ordered. -/
theorem Wf.hb_of_read_write (hW : G.Wf) {e e' : TEv C V T} (he : e ∈ G.E) (he' : e' ∈ G.E)
    (hne : e ≠ e') {c : C} (hr : c ∈ dom e.rd) (hw : c ∈ dom e'.wr) :
    G.hb e e' ∨ G.hb e' e := by
  classical
  obtain ⟨w, hrf⟩ := (hW.rf_dom e c).mpr ⟨he, hr⟩
  have he'c : e' ∈ G.co c := (hW.co_mem c e').mpr ⟨he', hw⟩
  cases w with
  | init =>
    exact Or.inl (TransGen.single (Or.inr ⟨c, Or.inr (Or.inr ⟨hne, he'c, Or.inl hrf⟩)⟩))
  | ev w₀ =>
    by_cases hw0 : w₀ = e'
    · rw [hw0] at hrf
      exact Or.inr (TransGen.single (Or.inr ⟨c, Or.inl hrf⟩))
    · have hw₀c : w₀ ∈ G.co c := (hW.co_mem c w₀).mpr (hW.rf_src e c w₀ hrf)
      rcases List.Before.total hw₀c he'c hw0 with h | h
      · exact Or.inl (TransGen.single
          (Or.inr ⟨c, Or.inr (Or.inr ⟨hne, he'c, Or.inr ⟨w₀, hrf, h⟩⟩)⟩))
      · exact Or.inr (TransGen.tail (TransGen.single (Or.inr ⟨c, Or.inr (Or.inl h)⟩))
          (Or.inr ⟨c, Or.inl hrf⟩))

/-- Lemma 4.7: two different events whose actions are not independent are
ordered by `hb`. -/
theorem Wf.hb_of_not_indep (hW : G.Wf) {e e' : TEv C V T} (he : e ∈ G.E) (he' : e' ∈ G.E)
    (hne : e ≠ e') (hd : ¬ e.act.Indep e'.act) : G.hb e e' ∨ G.hb e' e := by
  classical
  by_cases htok : e.tok = e'.tok
  · have hidx : e.idx ≠ e'.idx := fun h => hne (hW.idx_inj e he e' he' htok h)
    rcases Nat.lt_or_gt_of_ne hidx with h | h
    · exact Or.inl (TransGen.single (Or.inl ⟨he, he', htok, h⟩))
    · exact Or.inr (TransGen.single (Or.inl ⟨he', he, htok.symm, h⟩))
  by_cases hww : ∃ c, c ∈ dom e.wr ∧ c ∈ dom e'.wr
  · obtain ⟨c, hc, hc'⟩ := hww
    have h1 : e ∈ G.co c := (hW.co_mem c e).mpr ⟨he, hc⟩
    have h2 : e' ∈ G.co c := (hW.co_mem c e').mpr ⟨he', hc'⟩
    rcases List.Before.total h1 h2 hne with h | h
    · exact Or.inl (TransGen.single (Or.inr ⟨c, Or.inr (Or.inl h)⟩))
    · exact Or.inr (TransGen.single (Or.inr ⟨c, Or.inr (Or.inl h)⟩))
  by_cases h1 : ∃ c, c ∈ dom e.rd ∧ c ∈ dom e'.wr
  · obtain ⟨c, hr, hw⟩ := h1
    exact hW.hb_of_read_write he he' hne hr hw
  by_cases h2 : ∃ c, c ∈ dom e'.rd ∧ c ∈ dom e.wr
  · obtain ⟨c, hr, hw⟩ := h2
    exact (hW.hb_of_read_write he' he (Ne.symm hne) hr hw).symm
  exact absurd
    ⟨htok, fun c hc => ⟨fun hr => h2 ⟨c, hr, hc⟩, fun hw => hww ⟨c, hc, hw⟩⟩,
      fun c hc => ⟨fun hr => h1 ⟨c, hr, hc⟩, fun hw => hww ⟨c, hw, hc⟩⟩⟩ hd

/-! ### Linear extensions as lists -/

open Classical in
/-- A linear extension respects `hb`. -/
theorem IsLin.hb_before {L : List (TEv C V T)} (hL : G.IsLin L) {e e' : TEv C V T}
    (h : G.hb e e') : L.Before e e' := by
  induction h with
  | single h => exact hL.2.2 _ _ h
  | tail _ h ih => exact ih.trans (hL.2.2 _ _ h)

/-- The linear extensions of a graph with (C1) are the lists without
repetition of its events in which no event is before one of its
`base`-predecessors. -/
theorem Wf.isLin_iff_linExt_base (hW : G.Wf) (h1 : Maz.Acyclic G.base) {L : List (TEv C V T)} :
    G.IsLin L ↔ L.Nodup ∧ (∀ e, e ∈ L ↔ e ∈ G.E) ∧ LinExt G.base L := by
  classical
  constructor
  · intro hL
    exact ⟨hL.1, hL.2.1,
      (pairwise_iff_before hL.1).mpr fun a b hab hba => hab.asymm (hL.2.2 _ _ hba)⟩
  · rintro ⟨hnd, hmem, hlin⟩
    refine ⟨hnd, hmem, fun e e' h => ?_⟩
    obtain ⟨he, he'⟩ := hW.base_mem h
    have hne : e ≠ e' := fun heq => h1.irrefl e' (heq ▸ h)
    rcases List.Before.total ((hmem e).mpr he) ((hmem e').mpr he') hne with hb | hb
    · exact hb
    · exact absurd h ((pairwise_iff_before hnd).mp hlin e' e hb)

/-- The same with `hb` in the place of `base`: `Lin(G)` of Definition 3.8. -/
theorem Wf.isLin_iff_linExt (hW : G.Wf) (h1 : Maz.Acyclic G.base) {L : List (TEv C V T)} :
    G.IsLin L ↔ L.Nodup ∧ (∀ e, e ∈ L ↔ e ∈ G.E) ∧ LinExt G.hb L := by
  classical
  constructor
  · intro hL
    exact ⟨hL.1, hL.2.1,
      (pairwise_iff_before hL.1).mpr fun a b hab hba => hab.asymm (hL.hb_before hba)⟩
  · rintro ⟨hnd, hmem, hlin⟩
    exact (hW.isLin_iff_linExt_base h1).mpr
      ⟨hnd, hmem, List.Pairwise.imp (fun h hb => h (TransGen.single hb)) hlin⟩

end Graph

/-! ### The events of a word in the order of their addition (Proposition 4.2) -/

/-- The events of the graph of a word, in the order of their addition, are a
linear extension, and their actions are the word. -/
theorem gr_isLin (s : State C V) (σ : List (Action C V T)) :
    ∃ L, (gr s σ).IsLin L ∧ L.map TEv.act = σ := by
  classical
  induction σ using List.reverseRecOn with
  | nil =>
    refine ⟨[], ⟨List.nodup_nil, fun e => ?_, fun e e' h => ?_⟩, rfl⟩
    · simp [Graph.initial]
    · have := ((Graph.initial_wf s).base_mem h).1
      simp [Graph.initial] at this
  | append_singleton σ a ih =>
    obtain ⟨L, hL, hmap⟩ := ih
    have hW := gr_wf s σ
    have hnew : (gr s σ).newEv a ∉ L := fun h => hW.newEv_notMem a ((hL.2.1 _).mp h)
    refine ⟨L ++ [(gr s σ).newEv a], ⟨?_, fun e => ?_, fun x y h => ?_⟩, ?_⟩
    · refine List.Nodup.append hL.1 (List.nodup_singleton _) ?_
      intro x hx hx'
      rw [List.mem_singleton] at hx'
      exact hnew (hx' ▸ hx)
    · rw [gr_append_singleton, List.mem_append, List.mem_singleton, Graph.mem_app_E, hL.2.1]
      exact or_comm
    · rw [gr_append_singleton] at h
      rw [List.before_append_singleton_iff hnew]
      rcases Graph.app_base hW h with h' | hy
      · exact Or.inl (hL.2.2 _ _ h')
      · have hx : x ≠ (gr s σ).newEv a := by
          rintro rfl
          exact Graph.app_not_base_new hW h
        have hxE := ((hW.app a).base_mem h).1
        exact Or.inr ⟨(hL.2.1 x).mpr ((Graph.mem_app_E.mp hxE).resolve_left hx), hy⟩
    · rw [List.map_append, hmap]
      rfl

/-- Proposition 4.2: the graph of an initial part of a run is a prefix of the
graph of the run. -/
theorem isPrefix_gr_append {M : System C V T} {s : State C V} {σ₁ σ₂ : List (Action C V T)}
    (hσ : M.IsRun s (σ₁ ++ σ₂)) : (gr s σ₁).IsPrefix (gr s (σ₁ ++ σ₂)) := by
  classical
  obtain ⟨L, hL, hmap⟩ := gr_isLin s (σ₁ ++ σ₂)
  obtain ⟨L₁, L₂, rfl, h1, -⟩ := List.map_eq_append_iff.mp hmap
  obtain ⟨-, hgr⟩ := Graph.IsLin.replay_prefix (gr_valid hσ) L₁ L₂ hL
  rw [gr_s0, h1] at hgr
  exact ⟨L₁.toFinset, hL.isDown, hgr⟩

/-! ### Theorem 4.8 -/

/-- Theorem 4.8 (3): the runs with the graph of the run `σ` are the linear
extensions of the graph, read as words of actions. -/
theorem gr_eq_iff_lin {M : System C V T} {s : State C V} {σ σ' : List (Action C V T)}
    (hσ : M.IsRun s σ) :
    (M.IsRun s σ' ∧ gr s σ' = gr s σ) ↔ ∃ L, (gr s σ).IsLin L ∧ σ' = L.map TEv.act := by
  constructor
  · rintro ⟨-, hg⟩
    obtain ⟨L, hL, hmap⟩ := gr_isLin s σ'
    exact ⟨L, hg ▸ hL, hmap.symm⟩
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨hrun, hgr, -⟩ := Graph.Valid.replay (gr_valid hσ) hL
    rw [gr_s0] at hrun hgr
    exact ⟨hrun, hgr⟩

/-- Theorem 4.8 (3), last claim: runs with the same graph end in the same state. -/
theorem after_eq_of_gr_eq {s : State C V} {σ σ' : List (Action C V T)}
    (hg : gr s σ = gr s σ') : after s σ = after s σ' := by
  rw [← gr_final, ← gr_final, hg]

/-- One exchange of adjacent independent actions in a run gives a run with the
same graph. -/
theorem ActSwap.run_gr {M : System C V T} {s : State C V} {σ σ' : List (Action C V T)}
    (hσ : M.IsRun s σ) (h : ActSwap σ σ') : M.IsRun s σ' ∧ gr s σ' = gr s σ := by
  classical
  obtain ⟨α, β, a, b, rfl, rfl, hind⟩ := h
  have hV := gr_valid hσ
  obtain ⟨L, hL, hmap⟩ := gr_isLin s (α ++ a :: b :: β)
  obtain ⟨L₁, R, rfl, h1, hR⟩ := List.map_eq_append_iff.mp hmap
  obtain ⟨e, R', rfl, he, hR'⟩ := List.map_eq_cons_iff.mp hR
  obtain ⟨e', L₂, rfl, he', h2⟩ := List.map_eq_cons_iff.mp hR'
  have hind' : e.act.Indep e'.act := by rw [he, he']; exact hind
  have hb := (hV.wf.isLin_iff_linExt_base hV.cons.c1).mp hL
  have hsw : Swap (gr s (α ++ a :: b :: β)).base (L₁ ++ e :: e' :: L₂) (L₁ ++ e' :: e :: L₂) :=
    ⟨L₁, L₂, e, e', rfl, rfl, hV.wf.not_base_of_indep hind', hV.wf.not_base_of_indep hind'.symm⟩
  have hL' : (gr s (α ++ a :: b :: β)).IsLin (L₁ ++ e' :: e :: L₂) :=
    (hV.wf.isLin_iff_linExt_base hV.cons.c1).mpr
      ⟨hsw.perm.nodup_iff.mp hb.1, fun x => hsw.perm.mem_iff.symm.trans (hb.2.1 x),
        hsw.linExt hb.2.2⟩
  obtain ⟨hrun, hgr, -⟩ := Graph.Valid.replay hV hL'
  have hmap' : (L₁ ++ e' :: e :: L₂).map TEv.act = α ++ b :: a :: β := by
    simp [h1, he, he', h2]
  rw [gr_s0, hmap'] at hrun hgr
  exact ⟨hrun, hgr⟩

/-- Theorem 4.8 (1) and (2), from right to left: a word that is
swap-equivalent to a run is a run with the same graph. -/
theorem SwapEq.run_gr {M : System C V T} {s : State C V} {σ σ' : List (Action C V T)}
    (hσ : M.IsRun s σ) (h : SwapEq σ σ') : M.IsRun s σ' ∧ gr s σ' = gr s σ := by
  induction h with
  | refl => exact ⟨hσ, rfl⟩
  | tail _ hs ih =>
    obtain ⟨h1, h2⟩ := hs.run_gr ih.1
    exact ⟨h1, h2.trans ih.2⟩

/-- Exchanges of adjacent `hb`-incomparable events are exchanges of adjacent
independent actions. -/
theorem swapEq_map_of_swaps {G : Graph C V T} (hW : G.Wf) {L L' : List (TEv C V T)}
    (hsub : ∀ x ∈ L, x ∈ G.E) (hnd : L.Nodup) (h : ReflTransGen (Swap G.hb) L L') :
    SwapEq (L.map TEv.act) (L'.map TEv.act) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail u u' hst hs ih =>
    have hp : L.Perm u := swaps_perm hst
    obtain ⟨l₁, l₂, a, b, rfl, rfl, hab, hba⟩ := hs
    have ha : a ∈ G.E := hsub a (hp.mem_iff.mpr (by simp))
    have hb : b ∈ G.E := hsub b (hp.mem_iff.mpr (by simp))
    have hne : a ≠ b := by
      have h1 := (List.nodup_append.mp (hp.nodup_iff.mp hnd)).2.1
      intro heq
      exact (List.nodup_cons.mp h1).1 (heq ▸ List.mem_cons_self)
    have hind : a.act.Indep b.act := by
      by_contra hd
      rcases hW.hb_of_not_indep ha hb hne hd with h | h
      · exact hab h
      · exact hba h
    refine ReflTransGen.tail ih ⟨l₁.map TEv.act, l₂.map TEv.act, a.act, b.act, ?_, ?_, hind⟩
    · simp
    · simp

/-- Theorem 4.8 (2): a word has the graph of the run `σ` iff it is
swap-equivalent to `σ`. The text states this for two runs; the second word
need not be assumed a run, since both sides imply that it is one. -/
theorem gr_eq_iff_swapEq {M : System C V T} {s : State C V} {σ σ' : List (Action C V T)}
    (hσ : M.IsRun s σ) : gr s σ = gr s σ' ↔ SwapEq σ σ' := by
  classical
  constructor
  · intro hg
    have hV := gr_valid hσ
    obtain ⟨L, hL, hmap⟩ := gr_isLin s σ
    obtain ⟨L', hL', hmap'⟩ := gr_isLin s σ'
    rw [← hg] at hL'
    have h1 := (hV.wf.isLin_iff_linExt hV.cons.c1).mp hL
    have h2 := (hV.wf.isLin_iff_linExt hV.cons.c1).mp hL'
    have hperm : L.Perm L' :=
      (List.perm_ext_iff_of_nodup h1.1 h2.1).mpr fun x => (h1.2.1 x).trans (h2.2.1 x).symm
    have hsw := linExt_connected h1.2.2 h2.2.2 hperm h1.1
    have := swapEq_map_of_swaps hV.wf (fun x hx => (h1.2.1 x).mp hx) h1.1 hsw
    rwa [hmap, hmap'] at this
  · intro h
    exact (h.run_gr hσ).2.symm

/-- Theorem 4.8 (1): a word that is swap-equivalent to a run is a run. The
word is not assumed to be a run. -/
theorem SwapEq.isRun {M : System C V T} {s : State C V} {σ σ' : List (Action C V T)}
    (hσ : M.IsRun s σ) (h : SwapEq σ σ') : M.IsRun s σ' :=
  (h.run_gr hσ).1

end Tla
