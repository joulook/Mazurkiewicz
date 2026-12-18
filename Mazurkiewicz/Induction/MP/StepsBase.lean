import Mazurkiewicz.Induction.MP.Steps

/-!
# Message passing: steps and reachability for every def:model model (W1c)

`induction-popl`, `prelim.tex` (def:graph, def:model, def:step, prop:reach-exec) and `mp.tex`
(lem:prefix-steps), for the graphs and programs of the Must port and every model in the sense
of def:model: a consistency predicate on execution graphs with `cons(G_0)`, (A1) and (A2), and
no extensibility (`Steps.lean` covers the port's `Must.Model`, which assumes extensibility).

* def:graph (1)-(2): `Graph.EG`, the structural fields of the port's `Graph.Wf` without
  `rf_bot`, `rf_once` and `porf_irrefl`.
* def:model: `BModel`; every `Must.Model` is one (`Must.Model.toB`).
* `BExec B P G` is `G ∈ Exec_M(P)`; def:step: `BStep`; `BReach`; `BStepsN`.
* `bstep_iff_prefix`: a step is a one-event prefix extension into `Exec_M(P)`.
* prop:reach-exec: `breach_iff`; lem:prefix-steps: `prefix_steps_B`.
-/

namespace Must

open Relation

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

omit [DecidableEq Q] in
/-- Structural execution-graph validity in the Must representation (def:graph (1)-(2)).
For comparison with the paper: fix the initial memory, erase its initialization event and
empty coherence order, and store choice outcomes in `nd`. Labels keep the port's
communication tag (`Matches` requires a send and its receive to agree); `EG` does not fix
one tag per graph.
This excludes the model conditions `rf_bot`, `rf_once`, and acyclicity. -/
structure Graph.EG (G : Graph Q) : Prop where
  idx_inj    : ∀ e ∈ G.events, ∀ e' ∈ G.events, e.tid = e'.tid → e.idx = e'.idx → e = e'
  idx_contig : ∀ e ∈ G.events, ∀ i < e.idx, ∃ e' ∈ G.events, e'.tid = e.tid ∧ e'.idx = i
  rf_isSome  : ∀ e, (G.rf e).isSome ↔ e ∈ G.events ∧ e.IsRecv
  rf_mem     : ∀ r s, G.rf r = some (.snd s) → s ∈ G.events
  rf_match   : ∀ r s, G.rf r = some (.snd s) → s.Matches r
  nd_isSome  : ∀ e, (G.nd e).isSome ↔ e ∈ G.events ∧ e.IsND
  nd_mem     : ∀ e v, G.nd e = some v → v ∈ e.ndSet

namespace Graph

variable {G : Graph Q}

omit [DecidableEq Q] in
private theorem EG.rf_none (hG : G.EG) {e : Ev Q} (he : e ∉ G.events) : G.rf e = none := by
  have : ¬ (G.rf e).isSome := fun h => he ((hG.rf_isSome e).mp h).1
  simpa using this

omit [DecidableEq Q] in
private theorem EG.nd_none (hG : G.EG) {e : Ev Q} (he : e ∉ G.events) : G.nd e = none := by
  have : ¬ (G.nd e).isSome := fun h => he ((hG.nd_isSome e).mp h).1
  simpa using this

omit [DecidableEq Q] in
private theorem EG.mem_of_porfStep (hG : G.EG) {a b : Ev Q} (h : G.porfStep a b) :
    a ∈ G.events ∧ b ∈ G.events := by
  rcases h with ⟨ha, hb, -⟩ | ⟨hb, hrf⟩
  · exact ⟨ha, hb⟩
  · exact ⟨hG.rf_mem b a hrf, hb⟩

/-- On an `EG` graph a restriction depends only on the kept events of the graph. -/
private theorem EG.restrict_congr (hG : G.EG) {E E' : Finset (Ev Q)}
    (h : G.events ∩ E = G.events ∩ E') : G.restrict E = G.restrict E' := by
  have key : ∀ x ∈ G.events, (x ∈ E ↔ x ∈ E') := fun x hx => by
    constructor
    · intro hE
      have := Finset.mem_inter.mpr ⟨hx, hE⟩
      rw [h] at this
      exact (Finset.mem_inter.mp this).2
    · intro hE
      have := Finset.mem_inter.mpr ⟨hx, hE⟩
      rw [← h] at this
      exact (Finset.mem_inter.mp this).2
  apply Graph.ext
  · exact h
  · funext x
    by_cases hx : x ∈ G.events
    · by_cases hE : x ∈ E
      · have hE' := (key x hx).mp hE
        simp [hE, hE']
      · have hE' : x ∉ E' := fun h' => hE ((key x hx).mpr h')
        simp [hE, hE']
    · simp [hG.rf_none hx]
  · funext x
    by_cases hx : x ∈ G.events
    · by_cases hE : x ∈ E
      · have hE' := (key x hx).mp hE
        simp [hE, hE']
      · have hE' : x ∉ E' := fun h' => hE ((key x hx).mpr h')
        simp [hE, hE']
    · simp [hG.nd_none hx]

private theorem EG.restrict_self (hG : G.EG) : G.restrict G.events = G := by
  apply Graph.ext
  · exact Finset.inter_self _
  · funext x
    by_cases hx : x ∈ G.events
    · simp [hx]
    · simp [hx, hG.rf_none hx]
  · funext x
    by_cases hx : x ∈ G.events
    · simp [hx]
    · simp [hx, hG.nd_none hx]

private theorem EG.isPrefixOf_refl (hG : G.EG) : G.IsPrefixOf G := by
  refine ⟨G.events, fun a b h _ => ?_, hG.restrict_self.symm⟩
  have ha := (hG.mem_of_porfStep h).1
  exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨ha, ha⟩)

/-- A restriction of an `EG` graph to a `porf`-closed set is `EG`. -/
private theorem EG.restrict (hG : G.EG) {E : Finset (Ev Q)} (hE : G.Closed E) :
    (G.restrict E).EG := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e1 h1 e2 h2
    exact hG.idx_inj e1 (Finset.mem_inter.mp h1).1 e2 (Finset.mem_inter.mp h2).1
  · intro e1 h1 i hi
    obtain ⟨h1G, -⟩ := Finset.mem_inter.mp h1
    obtain ⟨e', he', ht, hi'⟩ := hG.idx_contig e1 h1G i hi
    exact ⟨e', Finset.mem_coe.mp (hE (Or.inl ⟨he', h1G, ht, by omega⟩) (Finset.mem_coe.mpr h1)),
      ht, hi'⟩
  · intro e1
    rw [restrict_rf, restrict_events, Finset.mem_inter]
    by_cases h : e1 ∈ E
    · simp [h, hG.rf_isSome]
    · simp [h]
  · intro r s h
    obtain ⟨h1, hrE⟩ := restrict_rf_eq_some h
    have hr : r ∈ G.events := ((hG.rf_isSome r).mp (by simp [h1])).1
    exact Finset.mem_coe.mp
      (hE (Or.inr ⟨hr, h1⟩) (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hr, hrE⟩)))
  · intro r s h
    exact hG.rf_match _ _ (restrict_rf_eq_some h).1
  · intro e1
    rw [restrict_nd, restrict_events, Finset.mem_inter]
    by_cases h : e1 ∈ E
    · simp [h, hG.nd_isSome]
    · simp [h]
  · intro e1 v h
    exact hG.nd_mem e1 v (restrict_nd_eq_some h).1

end Graph

namespace Ind

open Graph

/-- A1/A2 model on the represented execution graphs (def:model); no extensibility is
assumed. -/
structure BModel (Q : Type) [DecidableEq Q] [Membership Val Q] where
  /-- the consistency predicate -/
  cons : Graph Q → Prop
  /-- consistency is defined on execution graphs -/
  eg : ∀ G, cons G → G.EG
  /-- `cons(G_0^μ)` for every `μ`; with the initialization event and `μ` erased this is
  the one graph `Graph.empty` -/
  empty : cons Graph.empty
  /-- (A1) -/
  acyclic : ∀ G, cons G → ∀ a, ¬ G.porf a a
  /-- (A2) -/
  prefixClosed : ∀ G E, cons G → G.Closed E → cons (G.restrict E)

/-- Every `Must.Model` is a def:model model. -/
def _root_.Must.Model.toB (M : Model Q) : BModel Q where
  cons := M.cons
  eg := fun G h =>
    have w := M.wf G h
    ⟨w.idx_inj, w.idx_contig, w.rf_isSome, w.rf_mem, w.rf_match, w.nd_isSome, w.nd_mem⟩
  empty := M.empty
  acyclic := fun G h => (M.wf G h).porf_irrefl
  prefixClosed := M.prefixClosed

/-- `G ∈ Exec_M(P)`. -/
def BExec (B : BModel Q) (P : Program Q) (G : Graph Q) : Prop := P.Exec G ∧ B.cons G

/-- A step `G →_{P,M} G'` (def:step). -/
def BStep (B : BModel Q) (P : Program Q) (G G' : Graph Q) : Prop :=
  G.EG ∧ ∃ e, e ∉ G.events ∧ G'.events = insert e G.events ∧ G = G'.restrict G.events ∧
    P.Exec G' ∧ B.cons G'

/-- Reachability `G ∈ Reach_M(P)`: steps from the empty graph. -/
def BReach (B : BModel Q) (P : Program Q) (G : Graph Q) : Prop :=
  Relation.ReflTransGen (BStep B P) Graph.empty G

/-- `n` steps. -/
def BStepsN (B : BModel Q) (P : Program Q) : ℕ → Graph Q → Graph Q → Prop
  | 0, G, G' => G = G'
  | n + 1, G, G' => ∃ G'', BStepsN B P n G G'' ∧ BStep B P G'' G'

variable {B : BModel Q} {P : Program Q}

omit [Membership Val Q] in
/-- A prefix of an execution is an execution (as `exec_of_isPrefixOf` of `Programs.lean`,
which this file does not import). -/
private theorem exec_of_prefix {G G' : Graph Q} (hE : P.Exec G') (hp : G.IsPrefixOf G') :
    P.Exec G := by
  obtain ⟨E, hE', rfl⟩ := hp
  refine P.exec_of_agree hE fun x hx => ?_
  rw [restrict_events, Finset.mem_inter] at hx
  refine ⟨hx.1, fun y h1 h2 => ⟨?_, fun hy => ?_⟩⟩
  · rw [restrict_events, Finset.mem_inter]
    refine ⟨fun hy => ⟨hy, ?_⟩, fun h => h.1⟩
    have := hE' (Or.inl ⟨hy, hx.1, h1, h2⟩) (Finset.mem_coe.mpr (Finset.mem_inter.mpr hx))
    exact (Finset.mem_inter.mp (Finset.mem_coe.mp this)).2
  · have := hE' (Or.inl ⟨hy, hx.1, h1, h2⟩) (Finset.mem_coe.mpr (Finset.mem_inter.mpr hx))
    have hyE := (Finset.mem_inter.mp (Finset.mem_coe.mp this)).2
    simp [hyE]

/-- A step is a one-event prefix extension into `Exec_M(P)`. -/
theorem bstep_iff_prefix {G G' : Graph Q} :
    BStep B P G G' ↔
      G.IsPrefixOf G' ∧ G'.events.card = G.events.card + 1 ∧ BExec B P G' := by
  constructor
  · rintro ⟨hGe, e, he, hev, hres, hE', hc'⟩
    have hG'e := B.eg _ hc'
    have hsub : G.events ⊆ G'.events := fun x hx => by
      rw [hev]; exact Finset.mem_insert_of_mem hx
    refine ⟨⟨G.events, fun a b hab hb => ?_, hres⟩, ?_, hE', hc'⟩
    · have hbG : b ∈ G.events := (Finset.mem_inter.mp (Finset.mem_coe.mp hb)).2
      have haG' := (hG'e.mem_of_porfStep hab).1
      suffices a ∈ G.events from Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨haG', this⟩)
      rcases hab with ⟨-, -, ht, hi⟩ | ⟨-, hrf⟩
      · obtain ⟨e', he', ht', hi'⟩ := hGe.idx_contig b hbG a.idx hi
        have := hG'e.idx_inj e' (hsub he') a haG' (ht'.trans ht.symm) hi'
        exact this ▸ he'
      · have hrfG : G.rf b = some (.snd a) := by
          rw [hres]
          simpa [hbG] using hrf
        exact hGe.rf_mem _ _ hrfG
    · rw [hev, Finset.card_insert_of_notMem he]
  · rintro ⟨⟨E, hE, hGE⟩, hcard, hE', hc'⟩
    have hG'e := B.eg _ hc'
    have hGev : G.events = G'.events ∩ E := by rw [hGE, restrict_events]
    have hsub : G.events ⊆ G'.events := by rw [hGev]; exact Finset.inter_subset_left
    have hDne : (G'.events \ G.events).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h0
      have := Finset.card_le_card h0
      omega
    obtain ⟨e, heD⟩ := hDne
    obtain ⟨heG', heG⟩ := Finset.mem_sdiff.mp heD
    have hev : G'.events = insert e G.events :=
      (Finset.eq_of_subset_of_card_le (Finset.insert_subset heG' hsub)
        (by rw [Finset.card_insert_of_notMem heG]; omega)).symm
    have hGeg : G.EG := by rw [hGE]; exact hG'e.restrict hE
    refine ⟨hGeg, e, heG, hev, ?_, hE', hc'⟩
    calc G = G'.restrict E := hGE
      _ = G'.restrict G.events :=
        hG'e.restrict_congr (by rw [hGev, ← Finset.inter_assoc, Finset.inter_self])

private theorem BStepsN.rtg {n : ℕ} {G G' : Graph Q} (h : BStepsN B P n G G') :
    ReflTransGen (BStep B P) G G' := by
  induction n generalizing G' with
  | zero =>
    cases h
    exact ReflTransGen.refl
  | succ n ih =>
    obtain ⟨G'', h'', hs⟩ := h
    exact (ih h'').tail hs

/-- From a prefix `G` of a consistent execution `G'` with `n` more events, `n` steps reach
`G'`: remove a causally maximal event of `G'` outside `G`, and recurse. -/
private theorem stepsN_of_prefix {G : Graph Q} (n : ℕ) :
    ∀ {G' : Graph Q}, BExec B P G' → G.IsPrefixOf G' →
      G'.events.card = G.events.card + n → BStepsN B P n G G' := by
  induction n with
  | zero =>
    intro G' hG' hp hc
    have hEG := B.eg _ hG'.2
    have heq : G.events = G'.events :=
      Finset.eq_of_subset_of_card_le hp.events_subset (by omega)
    obtain ⟨E, -, hGE⟩ := hp
    change G = G'
    have hGev : G.events = G'.events ∩ E := by rw [hGE, restrict_events]
    rw [hGE, hEG.restrict_congr (E' := G'.events) (by rw [Finset.inter_self, ← hGev, heq]),
      hEG.restrict_self]
  | succ n ih =>
    intro G' hG' hp hc
    have hEG := B.eg _ hG'.2
    have hsub := hp.events_subset
    obtain ⟨E, hE, hGE⟩ := hp
    have hGev : G.events = G'.events ∩ E := by rw [hGE, restrict_events]
    have hDne : (G'.events \ G.events).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h0
      have := Finset.card_le_card h0
      omega
    obtain ⟨e, heD, hmax⟩ :=
      Maz.Acyclic.exists_maximal (r := G'.porfStep) (B.acyclic G' hG'.2) _ hDne
    obtain ⟨heG', heG⟩ := Finset.mem_sdiff.mp heD
    have hsink : ∀ b, ¬ G'.porfStep e b := by
      intro b hb
      have hbG' := (hEG.mem_of_porfStep hb).2
      by_cases hbG : b ∈ G.events
      · have hbE : b ∈ G'.events ∩ E := by rw [← hGev]; exact hbG
        have := Finset.mem_coe.mp (hE hb (Finset.mem_coe.mpr hbE))
        exact heG (by rw [hGev]; exact this)
      · exact hmax b (Finset.mem_sdiff.mpr ⟨hbG', hbG⟩) hb
    have hHc : G'.Closed (G'.events.erase e) := by
      intro a b hab _
      have ha := (hEG.mem_of_porfStep hab).1
      have hae : a ≠ e := fun h => hsink b (h ▸ hab)
      exact Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨ha, Finset.mem_erase.mpr ⟨hae, ha⟩⟩)
    have hHp : (G'.restrict (G'.events.erase e)).IsPrefixOf G' := ⟨_, hHc, rfl⟩
    have hH : BExec B P (G'.restrict (G'.events.erase e)) :=
      ⟨exec_of_prefix hG'.1 hHp, B.prefixClosed _ _ hG'.2 hHc⟩
    have hHcard : (G'.restrict (G'.events.erase e)).events.card + 1 = G'.events.card := by
      rw [restrict_events, Finset.inter_eq_right.mpr (Finset.erase_subset _ _)]
      exact Finset.card_erase_add_one heG'
    have hGH : G.IsPrefixOf (G'.restrict (G'.events.erase e)) := by
      refine ⟨E, fun a b hab hb => ?_, ?_⟩
      · have hb' := Finset.mem_coe.mp hb
        rw [restrict_events, Finset.mem_inter, Finset.mem_inter] at hb'
        have ha := Finset.mem_coe.mp (hE (porfStep_restrict_le _ hab)
          (Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hb'.1.1, hb'.2⟩)))
        have haG : a ∈ G.events := by rw [hGev]; exact ha
        have hae : a ≠ e := fun h => heG (h ▸ haG)
        obtain ⟨ha1, ha2⟩ := Finset.mem_inter.mp ha
        exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
          ⟨Finset.mem_inter.mpr ⟨ha1, Finset.mem_erase.mpr ⟨hae, ha1⟩⟩, ha2⟩)
      · rw [hGE, Graph.restrict_restrict]
        apply hEG.restrict_congr
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ⟨fun h => heG ?_, h1⟩, h2⟩
          rw [hGev, ← h]
          exact Finset.mem_inter.mpr ⟨h1, h2⟩
        · rintro ⟨h1, -, h2⟩
          exact ⟨h1, h2⟩
    have hs := ih hH hGH (by omega)
    change ∃ G'', BStepsN B P n G G'' ∧ BStep B P G'' G'
    exact ⟨_, hs, bstep_iff_prefix.mpr ⟨hHp, by omega, hG'⟩⟩

/-- prop:reach-exec for every def:model model. -/
theorem breach_iff {G : Graph Q} : BReach B P G ↔ BExec B P G := by
  constructor
  · intro (h : ReflTransGen (BStep B P) Graph.empty G)
    induction h with
    | refl => exact ⟨fun e he => by simp [Graph.empty] at he, B.empty⟩
    | tail _ hs _ =>
      obtain ⟨-, -, -, -, -, hE, hc⟩ := hs
      exact ⟨hE, hc⟩
  · intro h
    refine BStepsN.rtg (stepsN_of_prefix G.events.card h (empty_isPrefixOf G) ?_)
    rw [show (Graph.empty : Graph Q).events = ∅ from rfl, Finset.card_empty, zero_add]

/-- Every graph on a path of steps into an `EG` graph `G'` is a prefix of `G'`. -/
private theorem rtg_isPrefixOf {H G' : Graph Q} (h : ReflTransGen (BStep B P) H G')
    (hG' : G'.EG) : H.IsPrefixOf G' := by
  induction h with
  | refl => exact hG'.isPrefixOf_refl
  | tail _ hs ih =>
    have hb := bstep_iff_prefix.mp hs
    obtain ⟨hEG, -⟩ := hs
    exact (ih hEG).trans hb.1

/-- lem:prefix-steps for every def:model model. The paper's hypothesis `G ∈ Exec_M(P)`
is not listed: it follows from `hG'` and `hp`. The second part holds for every graph
from which `G'` is reachable, in particular for every graph on a path from `G` to `G'`. -/
theorem prefix_steps_B {G G' : Graph Q}
    (hG' : BExec B P G') (hp : G.IsPrefixOf G') :
    BStepsN B P (G'.events.card - G.events.card) G G' ∧
    ∀ H, Relation.ReflTransGen (BStep B P) H G' → H.IsPrefixOf G' := by
  have hle := Finset.card_le_card hp.events_subset
  exact ⟨stepsN_of_prefix _ hG' hp (by omega),
    fun H h2 => rtg_isPrefixOf h2 (B.eg _ hG'.2)⟩

end Ind

end Must
