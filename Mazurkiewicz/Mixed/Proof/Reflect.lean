import Mazurkiewicz.Mixed.Proof.Model
import Mazurkiewicz.Lib.ReachB
import Mazurkiewicz.Condpor.Rmw.TargetsFast

/-!
# Mixed M1: finite reflection of well-formedness and SC consistency

For a graph presented by a list `L` of its events and a list `locs` of the locations it uses
(`rf`/`mrf`/`nd` are `none` outside `L`, `co x = []` outside `locs`), `Wf` and `ConsSC` are
equivalent to finitary, decidable predicates (`wf_iff_fin`, `consSC_iff_fin`). Acyclicity is
decided by Condpor's `acyclicBF`, proved equal to `Maz.acyclicB` (`Lib/ReachB.lean`), whose
correctness `Maz.acyclicB_iff` is reused.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation

variable {Q : Type} [DecidableEq Q] [Membership Val Q] [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

instance (e : Ev Q) (x : Loc) : Decidable (e.IsReadOf x) := by unfold Ev.IsReadOf; infer_instance
instance (e : Ev Q) (x : Loc) : Decidable (e.IsWriteOf x) :=
  decidable_of_iff _ Ev.isWriteOf_iff.symm

/-- The send of a message source. -/
def sndOf : Option (Src Q) → Option (Ev Q)
  | some (.snd s) => some s
  | _ => none

/-- The write of a memory source. -/
def wOf : Option (MSrc Q) → Option (Ev Q)
  | some (.w w) => some w
  | _ => none

theorem mem_sndOf {o : Option (Src Q)} {s : Ev Q} : s ∈ (sndOf o).toList ↔ o = some (.snd s) := by
  rcases o with _ | _ | s' <;> simp [sndOf, eq_comm]

theorem mem_wOf {o : Option (MSrc Q)} {w : Ev Q} : w ∈ (wOf o).toList ↔ o = some (.w w) := by
  rcases o with _ | _ | w' <;> simp [wOf, eq_comm]

theorem mem_loc? {e : Ev Q} {x : Loc} {p : Prop} (h : e.lab.loc? = some x → p) :
    (∀ y ∈ e.lab.loc?.toList, y = x → p) := by
  intro y hy hyx; subst hyx; exact h (by simpa using hy)

namespace Graph

variable (G : Graph Q)

instance (a b : Ev Q) : Decidable (G.po a b) := by unfold po; infer_instance
instance (a b : Ev Q) : Decidable (G.rfRel a b) := by unfold rfRel; infer_instance
instance (a b : Ev Q) : Decidable (G.mrfRel a b) := by unfold mrfRel; infer_instance
instance (a b : Ev Q) : Decidable (G.porfStep a b) := by unfold porfStep; infer_instance

/-- `Wf` with every quantifier bounded by `L` or `locs`; causal acyclicity by `acyclicBF`. -/
def WfFin (L : List (Ev Q)) (locs : List Loc) : Prop :=
  (∀ e ∈ L, ∀ e' ∈ L, e.tid = e'.tid → e.idx = e'.idx → e = e') ∧
  (∀ e ∈ L, ∀ i < e.idx, ∃ e' ∈ L, e'.tid = e.tid ∧ e'.idx = i) ∧
  (∀ e ∈ L, ((G.rf e).isSome = true ↔ e.IsRecv)) ∧
  (∀ e ∈ L, G.rf e = some .bot → e.IsRecvNB) ∧
  (∀ r ∈ L, ∀ s ∈ (sndOf (G.rf r)).toList,
    s ∈ L ∧ s.Matches r ∧ ∀ r' ∈ L, G.rf r' = some (.snd s) → r = r') ∧
  (∀ e ∈ L, ((G.mrf e).isSome = true ↔ e.IsRead)) ∧
  (∀ r ∈ L, ∀ w ∈ (wOf (G.mrf r)).toList,
    w ∈ L ∧ ∃ x ∈ r.lab.loc?.toList, r.IsReadOf x ∧ w.IsWriteOf x) ∧
  (∀ e ∈ L, ((G.nd e).isSome = true ↔ e.IsND)) ∧
  (∀ e ∈ L, ∀ v ∈ (G.nd e).toList, v ∈ e.ndSet) ∧
  (∀ x ∈ locs, ∀ e ∈ G.co x ++ L, (e ∈ G.co x ↔ e ∈ L ∧ e.IsWriteOf x)) ∧
  (∀ e ∈ L, ∀ x ∈ e.lab.loc?.toList, e.IsWrite → x ∈ locs) ∧
  (∀ x ∈ locs, (G.co x).Nodup) ∧
  Condpor.Targets.acyclicBF (fun a b => decide (G.porfStep a b)) L = true

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 200000 in
instance (L : List (Ev Q)) (locs : List Loc) : Decidable (G.WfFin L locs) := by
  unfold WfFin; infer_instance

/-- One `hb` step with the location quantifiers bounded by `locs`. -/
def HbFin (locs : List Loc) (a b : Ev Q) : Prop :=
  G.porfStep a b ∨ (∃ x ∈ locs, (G.co x).Before a b) ∨
    (∃ x ∈ locs, a ∈ G.events ∧ a.IsReadOf x ∧ b ∈ G.co x ∧
      (G.mrf a = some .init ∨ ∃ w₀ ∈ (wOf (G.mrf a)).toList, (G.co x).Before w₀ b))

instance (locs : List Loc) (a b : Ev Q) : Decidable (G.HbFin locs a b) := by
  unfold HbFin; infer_instance

/-- The finite presentation of a graph. -/
structure Pres (L : List (Ev Q)) (locs : List Loc) : Prop where
  events : ∀ e, e ∈ G.events ↔ e ∈ L
  supp : ∀ e, e ∉ L → G.rf e = none ∧ G.mrf e = none ∧ G.nd e = none
  co : ∀ x, x ∉ locs → G.co x = []

variable {G}

theorem porfStep_target {a b : Ev Q} (h : G.porfStep a b) : b ∈ G.events := by
  rcases h with ⟨-, hb, -⟩ | ⟨hb, -⟩ | ⟨hb, -⟩ <;> exact hb

/-- Acyclicity of a decidable relation whose targets are in `L`, by `acyclicBF`. -/
theorem acyclic_iff_acyclicBF {R : Ev Q → Ev Q → Prop} [∀ a b, Decidable (R a b)] (L : List (Ev Q))
    (hsupp : ∀ a b, R a b → b ∈ L) :
    Maz.Acyclic R ↔ Condpor.Targets.acyclicBF (fun a b => decide (R a b)) L = true := by
  rw [Condpor.Targets.acyclicBF_eq,
    Maz.acyclicB_iff _ L (fun a b h => hsupp a b (of_decide_eq_true h))]
  have : (fun x y => decide (R x y) = true) = R := by
    funext x y; exact propext decide_eq_true_iff
  rw [this]

variable {L : List (Ev Q)} {locs : List Loc}

/-- Reflection of well-formedness. -/
theorem wf_iff_fin (hP : G.Pres L locs) : G.Wf ↔ G.WfFin L locs := by
  have hac : (∀ a, ¬ G.porf a a) ↔
      Condpor.Targets.acyclicBF (fun a b => decide (G.porfStep a b)) L = true :=
    acyclic_iff_acyclicBF L (fun a b h => (hP.events b).mp (porfStep_target h))
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hac.mp h.porf_irrefl⟩
    · intro e he e' he'
      exact h.idx_inj e ((hP.events e).mpr he) e' ((hP.events e').mpr he')
    · intro e he i hi
      obtain ⟨e', he', h1, h2⟩ := h.idx_contig e ((hP.events e).mpr he) i hi
      exact ⟨e', (hP.events e').mp he', h1, h2⟩
    · intro e he
      rw [h.rf_isSome]
      exact ⟨And.right, fun h' => ⟨(hP.events e).mpr he, h'⟩⟩
    · intro e _ hb; exact h.rf_bot e hb
    · intro r _ s hs
      have hrf := mem_sndOf.mp hs
      exact ⟨(hP.events s).mp (h.rf_mem r s hrf), h.rf_match r s hrf,
        fun r' _ h' => h.rf_once r r' s hrf h'⟩
    · intro e he
      rw [h.mrf_isSome]
      exact ⟨And.right, fun h' => ⟨(hP.events e).mpr he, h'⟩⟩
    · intro r _ w hw
      obtain ⟨hwE, x, hx, hwx⟩ := h.mrf_mem r w (mem_wOf.mp hw)
      exact ⟨(hP.events w).mp hwE, x, by simpa using (Ev.isReadOf_iff.mp hx).2, hx, hwx⟩
    · intro e he
      rw [h.nd_isSome]
      exact ⟨And.right, fun h' => ⟨(hP.events e).mpr he, h'⟩⟩
    · intro e _ v hv; exact h.nd_mem e v (by simpa using hv)
    · intro x _ e _
      rw [h.co_mem x e, hP.events e]
    · intro e he x hx hw
      by_contra hxl
      have hwx : e.IsWriteOf x := Ev.isWriteOf_iff.mpr ⟨hw, by simpa using hx⟩
      have := (h.co_mem x e).mpr ⟨(hP.events e).mpr he, hwx⟩
      rw [hP.co x hxl] at this
      exact List.not_mem_nil this
    · intro x _; exact h.co_nodup x
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    have inL : ∀ e, e ∈ G.events → e ∈ L := fun e => (hP.events e).mp
    have rfL : ∀ e, (G.rf e).isSome = true → e ∈ L := fun e hs => by
      by_contra hn; rw [(hP.supp e hn).1] at hs; cases hs
    have mrfL : ∀ e, (G.mrf e).isSome = true → e ∈ L := fun e hs => by
      by_contra hn; rw [(hP.supp e hn).2.1] at hs; cases hs
    have ndL : ∀ e, (G.nd e).isSome = true → e ∈ L := fun e hs => by
      by_contra hn; rw [(hP.supp e hn).2.2] at hs; cases hs
    exact {
      idx_inj := fun e he e' he' => h1 e (inL e he) e' (inL e' he')
      idx_contig := fun e he i hi => by
        obtain ⟨e', he', a, b⟩ := h2 e (inL e he) i hi
        exact ⟨e', (hP.events e').mpr he', a, b⟩
      rf_isSome := fun e => by
        by_cases he : e ∈ L
        · rw [h3 e he, hP.events]; exact ⟨fun h => ⟨he, h⟩, And.right⟩
        · rw [(hP.supp e he).1, hP.events]; simp [he]
      rf_bot := fun r hb => h4 r (rfL r (by rw [hb]; rfl)) hb
      rf_mem := fun r s hrf => (hP.events s).mpr
        (h5 r (rfL r (by rw [hrf]; rfl)) s (mem_sndOf.mpr hrf)).1
      rf_once := fun r r' s hrf hrf' =>
        (h5 r (rfL r (by rw [hrf]; rfl)) s (mem_sndOf.mpr hrf)).2.2 r'
          (rfL r' (by rw [hrf']; rfl)) hrf'
      rf_match := fun r s hrf => (h5 r (rfL r (by rw [hrf]; rfl)) s (mem_sndOf.mpr hrf)).2.1
      mrf_isSome := fun e => by
        by_cases he : e ∈ L
        · rw [h6 e he, hP.events]; exact ⟨fun h => ⟨he, h⟩, And.right⟩
        · rw [(hP.supp e he).2.1, hP.events]; simp [he]
      mrf_mem := fun r w hm => by
        obtain ⟨hw, x, -, hx, hwx⟩ := h7 r (mrfL r (by rw [hm]; rfl)) w (mem_wOf.mpr hm)
        exact ⟨(hP.events w).mpr hw, x, hx, hwx⟩
      nd_isSome := fun e => by
        by_cases he : e ∈ L
        · rw [h8 e he, hP.events]; exact ⟨fun h => ⟨he, h⟩, And.right⟩
        · rw [(hP.supp e he).2.2, hP.events]; simp [he]
      nd_mem := fun e v hv => h9 e (ndL e (by rw [hv]; rfl)) v (by simp [hv])
      co_mem := fun x e => by
        by_cases hx : x ∈ locs
        · by_cases he : e ∈ G.co x ++ L
          · rw [h10 x hx e he, hP.events]
          · rw [List.mem_append, not_or] at he
            rw [hP.events]
            exact ⟨fun h => absurd h he.1, fun h => absurd h.1 he.2⟩
        · rw [hP.co x hx, hP.events]
          simp only [List.not_mem_nil, false_iff, not_and]
          intro he hwx
          exact hx (h11 e he x (by simpa using (Ev.isWriteOf_iff.mp hwx).2) hwx.isWrite)
      co_nodup := fun x => by
        by_cases hx : x ∈ locs
        · exact h12 x hx
        · rw [hP.co x hx]; exact List.nodup_nil
      porf_irrefl := hac.mpr h13 }

/-- Bounded `hb` steps are `hb` steps. -/
theorem hbFin_iff (hP : G.Pres L locs) (a b : Ev Q) : G.HbFin locs a b ↔ G.hbStep a b := by
  unfold HbFin hbStep coRel frRel
  have hcox : ∀ x, x ∉ locs → G.co x = [] := hP.co
  constructor
  · rintro (h | ⟨x, -, h⟩ | ⟨x, -, ha, hx, hb, hs⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨x, h⟩)
    · refine Or.inr (Or.inr ⟨x, ha, hx, hb, ?_⟩)
      rcases hs with h | ⟨w₀, hw, hbw⟩
      · exact Or.inl h
      · exact Or.inr ⟨w₀, mem_wOf.mp hw, hbw⟩
  · rintro (h | ⟨x, h⟩ | ⟨x, ha, hx, hb, hs⟩)
    · exact Or.inl h
    · have hx : x ∈ locs := by
        by_contra hn; rw [hcox x hn] at h; exact List.not_mem_nil h.1
      exact Or.inr (Or.inl ⟨x, hx, h⟩)
    · have hxl : x ∈ locs := by
        by_contra hn; rw [hcox x hn] at hb; exact List.not_mem_nil hb
      refine Or.inr (Or.inr ⟨x, hxl, ha, hx, hb, ?_⟩)
      rcases hs with h | ⟨w₀, hw, hbw⟩
      · exact Or.inl h
      · exact Or.inr ⟨w₀, mem_wOf.mpr hw, hbw⟩

/-- Reflection of SC consistency. -/
theorem consSC_iff_fin (hP : G.Pres L locs) :
    Model.ConsSC G ↔ G.WfFin L locs ∧
      Condpor.Targets.acyclicBF (fun a b => decide (G.HbFin locs a b)) L = true := by
  unfold Model.ConsSC
  rw [← wf_iff_fin hP]
  refine and_congr_right fun hw => ?_
  have hR : G.HbFin locs = G.hbStep := by
    funext a b; exact propext (hbFin_iff hP a b)
  have := acyclic_iff_acyclicBF (R := G.HbFin locs) L (fun a b h => by
    rw [hR] at h
    refine (hP.events b).mp ?_
    rcases h with h | ⟨x, h⟩ | ⟨x, -, -, hb, -⟩
    · exact porfStep_target h
    · exact (hw.co_sub h.2.1)
    · exact hw.co_sub hb)
  rw [← this, hR]

end Graph

end Mixed.Pf
