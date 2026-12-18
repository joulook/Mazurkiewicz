import Mazurkiewicz.Induction.MP.CheckSound
import Mazurkiewicz.Induction.MP.StepsBase

/-!
# Message passing: errors as sends (lem:mp-errenc, executions)

`induction-popl`, `mp.tex`, lem:mp-errenc (mp.tex:432-444, paragraph mp.tex:427-431), for the
graphs and programs of the Must port. The terminal executions are in `MP/ErrSendTerm.lean`.

## Paper items covered

* The program `Q̂'` (mp.tex:435-438): `Program.errEnc`, with `errEnc_step`.
* "`Q̂'` is a message-passing program without error actions" (mp.tex:440): `errEnc_noError`;
  `errEnc_tagged` (the tag of the program is kept when the encoding uses that tag),
  `errEnc_onlySends` (`Q̂'_ν` only sends).
* "bounded by `n` iff `Q'` is" (mp.tex:440-441): `errEnc_bounded`.
* `Ψ` (mp.tex:438-439): `Graph.psiE`; its inverse `Graph.psiEInv`.
* "`Ψ` is a bijection from the executions of `Q'` onto the executions of `Q̂'`" (mp.tex:441-442):
  `psiE_bijOn_exec`, from `psiE_eg`, `psiE_exec`, `psiEInv_exec`, `psiEInv_psiE`,
  `psiE_psiEInv`.
* "that preserves traces and `cons_asyn`" (mp.tex:442): `psiE_trace` (with `psiE_cnt`,
  `psiE_retAt`), `psiE_cons_iff` (both directions).
* The restriction to consistent executions `Exec_asyn`: `psiE_bijOn_execM`.

## Differences from the paper

* Labels of the port carry a communication tag (rem:graph-differences (4)). `encLab m ν ve`
  encodes an error as the send `S_m(ν, v_e)` with a generic tag `m`, which is not constrained to
  be the tag of the program; the paper's instance is `m := .asyn` with `.asyn`-tagged programs
  (mp.tex:465); `errEnc_tagged` gives an `.asyn`-tagged `Q̂'` only for `m := .asyn`. The
  generalisation is harmless because no event reads the encoded send: `rf` is unchanged and
  `ν` never receives under `OnlySends`.
* `Val = ℕ` (inherited from the port).
* `Ψ⁻¹` (`psiEInv`) decodes exactly the label `send m ν ve`; on the executions of `Q̂'` these
  are "the sends to `ν`" of the proof (mp.tex:452) under `NoSendTo`.
* The port has no initial memory and no initialisation event, and stores ND outcomes separately
  (`Graph.nd`); "the initial memory of `Q'`" (mp.tex:438) has no counterpart.
* Paper sequential programs have prefix-closed domains and stop after an error for every
  appended value. A Lean `Program` requires neither: it is total on traces, and after an error
  only the trace extended by `none` must end the thread. This suffices for executions, but the
  program type is broader than the paper's.
* Thread identifiers are `ℕ`. The side conditions are universal: `NoSendTo ν` forbids a send to
  `ν` of every model and value after every trace of every identifier, listed or not;
  `OnlySends ν` constrains `P.step ν` after every trace.
* "executions" in the lemma means the structural executions of prelim.tex:315: execution graphs
  (`Graph.EG`, def:graph) that are executions of the program (`Program.Exec`). This is
  `psiE_bijOn_exec`. The consistent-execution theorem `psiE_bijOn_execM` is an additional
  restriction, not a second reading.
* `Ψ` is a function on all `Graph Q` values; the theorems about it assume `G.EG`. That
  hypothesis is needed: a graph with both `⟨t, 0, error⟩` and `⟨t, 0, S_m(ν, v_e)⟩` and empty
  `rf`, `nd` violates index uniqueness, but its image is a well-formed one-event graph, so
  `psiE_cons_iff` (and `wf_mapLabG_iff`) fail for it.
* `cons_asyn` is `Model.asyn.cons` (`= Graph.Wf`, `Model.asyn_cons_iff`); only the model `asyn`
  is treated (rem:mp-scope), not `p2p`.

## Conventions

Definitions in namespace `Must` (dot notation on the port's types), theorems in `Must.Ind`.
`Graph.mapLabG φ` (map every label by `φ`, keep `rf`, `nd`) is a helper: `psiE` and `psiEInv`
are its instances by `rfl`, and the structural facts are proved once for a map `φ` that changes
only labels that are neither receives nor ND labels, into such labels (`LabFix`).
-/

namespace Must

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-! ### Definitions -/

/-- The encoding of a label: `error ↦ S_m(ν, v_e)`, every other label unchanged. -/
def encLab (m : Comm) (ν : Tid) (ve : Val) : Lab Q → Lab Q
  | .error => .send m ν ve
  | l => l

/-- The decoding of a label: `S_m(ν, v_e) ↦ error`, every other label unchanged. -/
def decLab (m : Comm) (ν : Tid) (ve : Val) (l : Lab Q) : Lab Q :=
  if l = .send m ν ve then .error else l

/-- An event with its label mapped. -/
def Ev.mapLab (f : Lab Q → Lab Q) (e : Ev Q) : Ev Q := ⟨e.tid, e.idx, f e.lab⟩

/-- No action of `P` is a send to `ν` (any model, any value). -/
def Program.NoSendTo (P : Program Q) (ν : Tid) : Prop :=
  ∀ t u m' v, P.step t u ≠ some (.send m' ν v)

/-- `P_ν` returns only send actions. -/
def Program.OnlySends (P : Program Q) (ν : Tid) : Prop :=
  ∀ u l, P.step ν u = some l → l.IsSend

/-- No action of `P` is the error action. -/
def Program.NoError (P : Program Q) : Prop :=
  ∀ t u, P.step t u ≠ some .error

/-- `Q̂'` of lem:mp-errenc: every error action becomes the send `S_m(ν, v_e)`. -/
def Program.errEnc (P : Program Q) (m : Comm) (ν : Tid) (ve : Val) : Program Q where
  threads := P.threads
  nodup := P.nodup
  step t u := (P.step t u).map (encLab m ν ve)
  step_none t ht := by simp [P.step_none t ht]
  stop t u l h hs := by
    obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp h
    have hs' : l'.Stops := by cases l' <;> simp_all [encLab, Lab.Stops]
    simp [P.stop t u l' hl' hs']
  nd_ne t u S h := by
    obtain ⟨l', hl', he⟩ := Option.map_eq_some_iff.mp h
    have : l' = .nd S := by cases l' <;> simp_all [encLab]
    exact P.nd_ne t u S (this ▸ hl')

/-- `Ψ`: every error event `⟨t, i, error⟩` becomes `⟨t, i, S_m(ν, v_e)⟩`; `rf`, `nd` are kept
(on an `EG` graph they are `none` at the renamed events on both sides). -/
def Graph.psiE (m : Comm) (ν : Tid) (ve : Val) (G : Graph Q) : Graph Q where
  events := G.events.image (Ev.mapLab (encLab m ν ve))
  rf := G.rf
  nd := G.nd

/-- `Ψ⁻¹`: every event labelled `S_m(ν, v_e)` becomes an error event. -/
def Graph.psiEInv (m : Comm) (ν : Tid) (ve : Val) (H : Graph Q) : Graph Q where
  events := H.events.image (Ev.mapLab (decLab m ν ve))
  rf := H.rf
  nd := H.nd

/-- Helper: every label mapped by `φ`, `rf` and `nd` kept. -/
def Graph.mapLabG (φ : Lab Q → Lab Q) (G : Graph Q) : Graph Q where
  events := G.events.image (Ev.mapLab φ)
  rf := G.rf
  nd := G.nd

namespace Ind

open Graph Relation

/-! ### A label map that fixes receives and ND labels -/

/-- `φ` changes only labels that are neither receives nor ND labels, into such labels. -/
def LabFix (φ : Lab Q → Lab Q) : Prop :=
  ∀ l, φ l ≠ l → ¬ l.IsRecv ∧ ¬ l.IsND ∧ ¬ (φ l).IsRecv ∧ ¬ (φ l).IsND

section MapLab

variable {φ : Lab Q → Lab Q} {G : Graph Q}

omit [DecidableEq Q] [Membership Val Q] in
theorem mapLab_eq_self {e : Ev Q} (h : φ e.lab = e.lab) : e.mapLab φ = e := by
  change (⟨e.tid, e.idx, φ e.lab⟩ : Ev Q) = e
  rw [h]

omit [DecidableEq Q] [Membership Val Q] in
theorem LabFix.fixed (hφ : LabFix φ) {l : Lab Q} (h : l.IsRecv ∨ l.IsND) : φ l = l := by
  by_contra hne
  have := hφ l hne
  tauto

omit [DecidableEq Q] [Membership Val Q] in
theorem LabFix.isRecv_iff (hφ : LabFix φ) (e : Ev Q) : (e.mapLab φ).IsRecv ↔ e.IsRecv := by
  by_cases h : φ e.lab = e.lab
  · rw [mapLab_eq_self h]
  · have := hφ _ h
    change (φ e.lab).IsRecv ↔ e.lab.IsRecv
    tauto

omit [DecidableEq Q] [Membership Val Q] in
theorem LabFix.isND_iff (hφ : LabFix φ) (e : Ev Q) : (e.mapLab φ).IsND ↔ e.IsND := by
  by_cases h : φ e.lab = e.lab
  · rw [mapLab_eq_self h]
  · have := hφ _ h
    change (φ e.lab).IsND ↔ e.lab.IsND
    tauto

omit [DecidableEq Q] in
theorem mapLab_inj (hG : G.EG) {a b : Ev Q} (ha : a ∈ G.events) (hb : b ∈ G.events)
    (h : a.mapLab φ = b.mapLab φ) : a = b :=
  hG.idx_inj a ha b hb (by have := congrArg Ev.tid h; exact this)
    (by have := congrArg Ev.idx h; exact this)

omit [Membership Val Q] in
theorem mem_mapLabG {e : Ev Q} :
    e ∈ (G.mapLabG φ).events ↔ ∃ a ∈ G.events, a.mapLab φ = e := Finset.mem_image

omit [Membership Val Q] in
theorem mem_mapLabG_of_fix {a : Ev Q} (ha : a ∈ G.events) (h : φ a.lab = a.lab) :
    a ∈ (G.mapLabG φ).events :=
  mem_mapLabG.mpr ⟨a, ha, mapLab_eq_self h⟩

omit [Membership Val Q] in
theorem mem_mapLabG_iff (hφ : LabFix φ) {e : Ev Q} (he : e.IsRecv ∨ e.IsND) :
    e ∈ (G.mapLabG φ).events ↔ e ∈ G.events := by
  constructor
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_mapLabG.mp h
    have ha' : a.lab.IsRecv ∨ a.lab.IsND := by
      rcases he with h1 | h1
      · exact Or.inl ((hφ.isRecv_iff a).mp h1)
      · exact Or.inr ((hφ.isND_iff a).mp h1)
    rwa [mapLab_eq_self (hφ.fixed ha')]
  · intro h
    exact mem_mapLabG_of_fix h (hφ.fixed he)

omit [DecidableEq Q] in
theorem rf_none_of_not_recv (hG : G.EG) {e : Ev Q} (h : ¬ e.lab.IsRecv) : G.rf e = none := by
  have : ¬ (G.rf e).isSome := fun h' => h ((hG.rf_isSome e).mp h').2
  simpa using this

omit [DecidableEq Q] in
theorem nd_none_of_not_nd (hG : G.EG) {e : Ev Q} (h : ¬ e.lab.IsND) : G.nd e = none := by
  have : ¬ (G.nd e).isSome := fun h' => h ((hG.nd_isSome e).mp h').2
  simpa using this

omit [DecidableEq Q] in
theorem eg_of_wf (hG : G.Wf) : G.EG :=
  ⟨hG.idx_inj, hG.idx_contig, hG.rf_isSome, hG.rf_mem, hG.rf_match, hG.nd_isSome, hG.nd_mem⟩

theorem mapLabG_eg (hφ : LabFix φ) (hG : G.EG)
    (hsrc : ∀ r s, G.rf r = some (.snd s) → φ s.lab = s.lab) : (G.mapLabG φ).EG where
  idx_inj := by
    intro e he e' he' ht hi
    obtain ⟨a, ha, rfl⟩ := mem_mapLabG.mp he
    obtain ⟨b, hb, rfl⟩ := mem_mapLabG.mp he'
    rw [hG.idx_inj a ha b hb ht hi]
  idx_contig := by
    intro e he i hi
    obtain ⟨a, ha, rfl⟩ := mem_mapLabG.mp he
    obtain ⟨a', ha', ht, hi'⟩ := hG.idx_contig a ha i hi
    exact ⟨a'.mapLab φ, mem_mapLabG.mpr ⟨a', ha', rfl⟩, ht, hi'⟩
  rf_isSome := by
    intro e
    change (G.rf e).isSome ↔ _
    rw [hG.rf_isSome e]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(mem_mapLabG_iff hφ (Or.inl h2)).mpr h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(mem_mapLabG_iff hφ (Or.inl h2)).mp h1, h2⟩
  rf_mem := fun r s h => mem_mapLabG_of_fix (hG.rf_mem r s h) (hsrc r s h)
  rf_match := hG.rf_match
  nd_isSome := by
    intro e
    change (G.nd e).isSome ↔ _
    rw [hG.nd_isSome e]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(mem_mapLabG_iff hφ (Or.inr h2)).mpr h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(mem_mapLabG_iff hφ (Or.inr h2)).mp h1, h2⟩
  nd_mem := hG.nd_mem

omit [DecidableEq Q] in
theorem ret_mapLab (hφ : LabFix φ) (hG : G.EG) (a : Ev Q) : G.ret (a.mapLab φ) = G.ret a := by
  by_cases h : φ a.lab = a.lab
  · rw [mapLab_eq_self h]
  · obtain ⟨h1, h2, h3, h4⟩ := hφ _ h
    have r1 : G.rf a = none := rf_none_of_not_recv hG h1
    have r2 : G.rf (a.mapLab φ) = none := rf_none_of_not_recv hG h3
    have n1 : G.nd a = none := nd_none_of_not_nd hG h2
    have n2 : G.nd (a.mapLab φ) = none := nd_none_of_not_nd hG h4
    simp [Graph.ret, r1, r2, n1, n2]

theorem retAt_mapLabG (hφ : LabFix φ) (hG : G.EG) (t : Tid) (i : ℕ) :
    (G.mapLabG φ).retAt t i = G.retAt t i := by
  unfold Graph.retAt
  congr 1
  change ((G.events.image (Ev.mapLab φ)).filter (fun e => e.tid = t ∧ e.idx = i)).sup
    (fun e => Graph.encR (G.ret e)) = _
  rw [Finset.filter_image, Finset.sup_image]
  refine Finset.sup_congr rfl (fun a _ => ?_)
  simp only [Function.comp, ret_mapLab hφ hG]

theorem cnt_mapLabG (hG : G.EG) (t : Tid) :
    (G.mapLabG φ).cnt t = G.cnt t := by
  unfold Graph.cnt
  change ((G.events.image (Ev.mapLab φ)).filter (fun e => e.tid = t)).card = _
  rw [Finset.filter_image]
  exact Finset.card_image_of_injOn (fun a ha b hb h =>
    mapLab_inj hG (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h)

theorem traceBefore_mapLabG (hφ : LabFix φ) (hG : G.EG) (t : Tid) (i : ℕ) :
    (G.mapLabG φ).traceBefore t i = G.traceBefore t i := by
  unfold Graph.traceBefore
  congr 1
  funext j
  exact retAt_mapLabG hφ hG t j

theorem trace_mapLabG (hφ : LabFix φ) (hG : G.EG) (t : Tid) :
    (G.mapLabG φ).trace t = G.trace t := by
  unfold Graph.trace
  rw [cnt_mapLabG hG, traceBefore_mapLabG hφ hG]

theorem porfStep_mapLab (hφ : LabFix φ) (hG : G.EG)
    (hsrc : ∀ r s, G.rf r = some (.snd s) → φ s.lab = s.lab) {a b : Ev Q}
    (h : G.porfStep a b) : (G.mapLabG φ).porfStep (a.mapLab φ) (b.mapLab φ) := by
  rcases h with ⟨ha, hb, ht, hi⟩ | ⟨hb, hrf⟩
  · exact Or.inl ⟨mem_mapLabG.mpr ⟨a, ha, rfl⟩, mem_mapLabG.mpr ⟨b, hb, rfl⟩, ht, hi⟩
  · have hR : b.lab.IsRecv := ((hG.rf_isSome b).mp (by simp [hrf])).2
    rw [mapLab_eq_self (hsrc b a hrf), mapLab_eq_self (hφ.fixed (Or.inl hR))]
    exact Or.inr ⟨mem_mapLabG_of_fix hb (hφ.fixed (Or.inl hR)), hrf⟩

theorem porfStep_mapLab_down (hφ : LabFix φ) (hG : G.EG)
    (hsrc : ∀ r s, G.rf r = some (.snd s) → φ s.lab = s.lab) {x y : Ev Q}
    (h : (G.mapLabG φ).porfStep x y) {a : Ev Q} (ha : a ∈ G.events) (hax : a.mapLab φ = x) :
    ∃ b ∈ G.events, b.mapLab φ = y ∧ G.porfStep a b := by
  rcases h with ⟨-, hy, ht, hi⟩ | ⟨-, hrf⟩
  · obtain ⟨b, hb, rfl⟩ := mem_mapLabG.mp hy
    subst hax
    exact ⟨b, hb, rfl, Or.inl ⟨ha, hb, ht, hi⟩⟩
  · change G.rf y = some (.snd x) at hrf
    have hy' := (hG.rf_isSome y).mp (by simp [hrf])
    have hx' : x ∈ G.events := hG.rf_mem y x hrf
    have hax' : a = x := mapLab_inj hG ha hx' (hax.trans (mapLab_eq_self (hsrc y x hrf)).symm)
    subst hax'
    exact ⟨y, hy'.1, mapLab_eq_self (hφ.fixed (Or.inl hy'.2)), Or.inr ⟨hy'.1, hrf⟩⟩

theorem porf_irrefl_mapLabG_iff (hφ : LabFix φ) (hG : G.EG)
    (hsrc : ∀ r s, G.rf r = some (.snd s) → φ s.lab = s.lab) :
    (∀ x, ¬ (G.mapLabG φ).porf x x) ↔ ∀ a, ¬ G.porf a a := by
  constructor
  · intro h a ha
    exact h (a.mapLab φ)
      (TransGen.lift (Ev.mapLab φ) (fun _ _ h2 => porfStep_mapLab hφ hG hsrc h2) a a ha)
  · intro h x hx
    have hxm : x ∈ (G.mapLabG φ).events := by
      obtain ⟨c, hc, -⟩ := TransGen.head'_iff.mp hx
      rcases hc with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1
      · exact (mapLabG_eg hφ hG hsrc).rf_mem c x h2
    obtain ⟨a, ha, rfl⟩ := mem_mapLabG.mp hxm
    have key : ∀ y, TransGen (G.mapLabG φ).porfStep (a.mapLab φ) y →
        ∃ b ∈ G.events, b.mapLab φ = y ∧ TransGen G.porfStep a b := by
      intro y hy
      induction hy with
      | single h1 =>
        obtain ⟨b, hb, hby, hab⟩ := porfStep_mapLab_down hφ hG hsrc h1 ha rfl
        exact ⟨b, hb, hby, .single hab⟩
      | tail _ h1 ih =>
        obtain ⟨b, hb, hbx, hab⟩ := ih
        obtain ⟨c, hc, hcy, hbc⟩ := porfStep_mapLab_down hφ hG hsrc h1 hb hbx
        exact ⟨c, hc, hcy, hab.tail hbc⟩
    obtain ⟨b, hb, hba, hab⟩ := key _ hx
    have := mapLab_inj hG hb ha hba
    subst this
    exact h b hab

theorem wf_mapLabG_iff (hφ : LabFix φ) (hG : G.EG)
    (hsrc : ∀ r s, G.rf r = some (.snd s) → φ s.lab = s.lab) :
    (G.mapLabG φ).Wf ↔ G.Wf := by
  have hG' := mapLabG_eg hφ hG hsrc
  have hp := porf_irrefl_mapLabG_iff hφ hG hsrc
  constructor
  · intro h
    exact ⟨hG.idx_inj, hG.idx_contig, hG.rf_isSome, h.rf_bot, hG.rf_mem, h.rf_once,
      hG.rf_match, hG.nd_isSome, hG.nd_mem, hp.mp h.porf_irrefl⟩
  · intro h
    exact ⟨hG'.idx_inj, hG'.idx_contig, hG'.rf_isSome, h.rf_bot, hG'.rf_mem, h.rf_once,
      hG'.rf_match, hG'.nd_isSome, hG'.nd_mem, hp.mpr h.porf_irrefl⟩

end MapLab

variable {m : Comm} {ν : Tid} {ve : Val} {P : Program Q} {G H : Graph Q}

/-! ### Labels -/

omit [DecidableEq Q] [Membership Val Q] in
theorem encLab_of_isSend {l : Lab Q} (h : l.IsSend) : encLab m ν ve l = l := by
  cases l <;> simp_all [Lab.IsSend, encLab]

omit [DecidableEq Q] [Membership Val Q] in
theorem encLab_ne_error (l : Lab Q) : encLab m ν ve l ≠ .error := by
  cases l <;> simp [encLab]

omit [Membership Val Q] in
theorem decLab_encLab {l : Lab Q} (h : l ≠ .send m ν ve) :
    decLab m ν ve (encLab m ν ve l) = l := by
  cases l <;> simp_all [encLab, decLab]

omit [Membership Val Q] in
theorem encLab_decLab {l : Lab Q} (h : l ≠ .error) : encLab m ν ve (decLab m ν ve l) = l := by
  unfold decLab
  split_ifs with h1
  · rw [h1]
    rfl
  · cases l <;> simp_all [encLab]

omit [DecidableEq Q] [Membership Val Q] in
theorem encLab_labFix : LabFix (encLab (Q := Q) m ν ve) := by
  intro l h
  cases l <;> simp_all [encLab, Lab.IsRecv, Lab.IsND]

omit [Membership Val Q] in
theorem decLab_labFix : LabFix (decLab (Q := Q) m ν ve) := by
  intro l h
  unfold decLab at h ⊢
  split_ifs at h ⊢ with h1
  · subst h1
    simp [Lab.IsRecv, Lab.IsND]
  · exact absurd rfl h

omit [Membership Val Q] in
theorem psiE_eq_mapLabG : G.psiE m ν ve = G.mapLabG (encLab m ν ve) := rfl

omit [Membership Val Q] in
theorem psiEInv_eq_mapLabG : H.psiEInv m ν ve = H.mapLabG (decLab m ν ve) := rfl

omit [DecidableEq Q] in
theorem encLab_src (hG : G.EG) :
    ∀ r s, G.rf r = some (.snd s) → encLab m ν ve s.lab = s.lab :=
  fun r s h => encLab_of_isSend (hG.rf_match r s h).isSend

/-! ### lem:mp-errenc: the program -/

omit [DecidableEq Q] [Membership Val Q] in
theorem errEnc_step (t : Tid) (u : List (Option Val)) :
    (P.errEnc m ν ve).step t u = (P.step t u).map (encLab m ν ve) := rfl

omit [DecidableEq Q] [Membership Val Q] in
/-- `Q̂'` has no error action. -/
theorem errEnc_noError : (P.errEnc m ν ve).NoError := by
  intro t u h
  rw [errEnc_step] at h
  obtain ⟨l, -, hl⟩ := Option.map_eq_some_iff.mp h
  exact encLab_ne_error l hl

omit [DecidableEq Q] [Membership Val Q] in
/-- `Q̂'` is bounded by `n` iff `Q'` is. -/
theorem errEnc_bounded (n : ℕ) : (P.errEnc m ν ve).Bounded n ↔ P.Bounded n := by
  refine forall_congr' (fun t => forall_congr' (fun u => imp_congr_right (fun _ => ?_)))
  exact Option.map_eq_none_iff

omit [DecidableEq Q] [Membership Val Q] in
/-- `Q̂'` keeps the tag of the program. -/
theorem errEnc_tagged (hP : P.Tagged m) : (P.errEnc m ν ve).Tagged m := by
  intro t u l h
  rw [errEnc_step] at h
  obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp h
  have := hP t u l' hl'
  cases l' <;> simp_all [encLab, Lab.model?]

omit [DecidableEq Q] [Membership Val Q] in
theorem errEnc_onlySends (hos : P.OnlySends ν) : (P.errEnc m ν ve).OnlySends ν := by
  intro u l h
  rw [errEnc_step] at h
  obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp h
  rw [encLab_of_isSend (hos u l' hl')]
  exact hos u l' hl'

/-! ### lem:mp-errenc: `Ψ` on graphs -/

theorem psiE_eg (hG : G.EG) : (G.psiE m ν ve).EG :=
  mapLabG_eg encLab_labFix hG (encLab_src hG)

theorem psiE_cnt (hG : G.EG) (t : Tid) : (G.psiE m ν ve).cnt t = G.cnt t :=
  cnt_mapLabG hG t

theorem psiE_retAt (hG : G.EG) (t : Tid) (i : ℕ) :
    (G.psiE m ν ve).retAt t i = G.retAt t i :=
  retAt_mapLabG encLab_labFix hG t i

theorem psiE_traceBefore (hG : G.EG) (t : Tid) (i : ℕ) :
    (G.psiE m ν ve).traceBefore t i = G.traceBefore t i :=
  traceBefore_mapLabG encLab_labFix hG t i

/-- `Ψ` preserves traces. -/
theorem psiE_trace (hG : G.EG) (t : Tid) : (G.psiE m ν ve).trace t = G.trace t :=
  trace_mapLabG encLab_labFix hG t

/-- `Ψ` preserves `cons_asyn` (in both directions). -/
theorem psiE_cons_iff (hG : G.EG) :
    (Model.asyn : Model Q).cons (G.psiE m ν ve) ↔ (Model.asyn : Model Q).cons G := by
  rw [Model.asyn_cons_iff, Model.asyn_cons_iff]
  exact wf_mapLabG_iff encLab_labFix hG (encLab_src hG)

/-- An execution of `P` goes to an execution of `Q̂'`. -/
theorem psiE_exec (hG : G.EG) (hE : P.Exec G) : (P.errEnc m ν ve).Exec (G.psiE m ν ve) := by
  intro e he
  rw [psiE_eq_mapLabG] at he ⊢
  obtain ⟨a, ha, rfl⟩ := mem_mapLabG.mp he
  change (P.step a.tid ((G.mapLabG (encLab m ν ve)).traceBefore a.tid a.idx)).map
    (encLab m ν ve) = some (encLab m ν ve a.lab)
  rw [traceBefore_mapLabG encLab_labFix hG, hE a ha]
  rfl

/-- An execution of `Q̂'` comes back to an execution of `P`. -/
theorem psiEInv_exec (hns : P.NoSendTo ν) (hos : P.OnlySends ν) (hH : H.EG)
    (hE : (P.errEnc m ν ve).Exec H) :
    (H.psiEInv m ν ve).EG ∧ P.Exec (H.psiEInv m ν ve) := by
  have hsrc : ∀ r s, H.rf r = some (.snd s) → decLab m ν ve s.lab = s.lab := by
    intro r s h
    by_contra hne
    have hs : s.lab = .send m ν ve := by
      by_contra h1
      exact hne (by simp [decLab, h1])
    obtain ⟨m', v, hd⟩ := (hH.rf_match r s h).dst
    have hrt : r.tid = ν := by
      rw [hs] at hd
      injection hd with _ h2
      exact h2.symm
    have hr := (hH.rf_isSome r).mp (by simp [h])
    have hl := hE r hr.1
    rw [errEnc_step] at hl
    obtain ⟨l', hl', hel⟩ := Option.map_eq_some_iff.mp hl
    rw [hrt] at hl'
    have hS := hos _ l' hl'
    have hR : r.lab.IsRecv := hr.2
    rw [← hel, encLab_of_isSend hS] at hR
    exact hS.not_isRecv hR
  refine ⟨mapLabG_eg decLab_labFix hH hsrc, ?_⟩
  intro e he
  rw [psiEInv_eq_mapLabG] at he ⊢
  obtain ⟨a, ha, rfl⟩ := mem_mapLabG.mp he
  change P.step a.tid ((H.mapLabG (decLab m ν ve)).traceBefore a.tid a.idx) =
    some (decLab m ν ve a.lab)
  rw [traceBefore_mapLabG decLab_labFix hH]
  have hl := hE a ha
  rw [errEnc_step] at hl
  obtain ⟨l', hl', hel⟩ := Option.map_eq_some_iff.mp hl
  rw [hl', ← hel, decLab_encLab (fun h => hns _ _ m ve (h ▸ hl'))]

set_option linter.unusedVariables false in
/-- `Ψ⁻¹ ∘ Ψ` is the identity on the executions of `P`. (`hG` is part of the design's
statement; the proof does not use it.) -/
theorem psiEInv_psiE (hns : P.NoSendTo ν) (hG : G.EG) (hE : P.Exec G) :
    (G.psiE m ν ve).psiEInv m ν ve = G := by
  apply Graph.ext
  · change (G.events.image (Ev.mapLab (encLab m ν ve))).image (Ev.mapLab (decLab m ν ve)) =
      G.events
    rw [Finset.image_image]
    calc _ = G.events.image id := Finset.image_congr (fun a ha => ?_)
      _ = G.events := Finset.image_id
    have hl : a.lab ≠ .send m ν ve := fun h => hns _ _ m ve (h ▸ hE a (Finset.mem_coe.mp ha))
    change (⟨a.tid, a.idx, decLab m ν ve (encLab m ν ve a.lab)⟩ : Ev Q) = a
    rw [decLab_encLab hl]
  · rfl
  · rfl

set_option linter.unusedVariables false in
/-- `Ψ ∘ Ψ⁻¹` is the identity on the executions of `Q̂'`. (`hH` is part of the design's
statement; the proof does not use it.) -/
theorem psiE_psiEInv (hH : H.EG) (hE : (P.errEnc m ν ve).Exec H) :
    (H.psiEInv m ν ve).psiE m ν ve = H := by
  apply Graph.ext
  · change (H.events.image (Ev.mapLab (decLab m ν ve))).image (Ev.mapLab (encLab m ν ve)) =
      H.events
    rw [Finset.image_image]
    calc _ = H.events.image id := Finset.image_congr (fun a ha => ?_)
      _ = H.events := Finset.image_id
    have hl := hE a (Finset.mem_coe.mp ha)
    rw [errEnc_step] at hl
    obtain ⟨l', -, hel⟩ := Option.map_eq_some_iff.mp hl
    have hne : a.lab ≠ .error := fun h => encLab_ne_error l' (hel.trans h)
    change (⟨a.tid, a.idx, encLab m ν ve (decLab m ν ve a.lab)⟩ : Ev Q) = a
    rw [encLab_decLab hne]
  · rfl
  · rfl

/-- lem:mp-errenc: `Ψ` is a bijection from the executions of `Q'` onto the executions of `Q̂'`
(execution graphs of def:graph that are executions, prelim.tex:315). -/
theorem psiE_bijOn_exec (hns : P.NoSendTo ν) (hos : P.OnlySends ν) :
    Set.BijOn (Graph.psiE m ν ve) {G | G.EG ∧ P.Exec G}
      {H | H.EG ∧ (P.errEnc m ν ve).Exec H} := by
  refine ⟨fun G hG => ⟨psiE_eg hG.1, psiE_exec hG.1 hG.2⟩, fun G hG G' hG' h => ?_,
    fun H hH => ?_⟩
  · rw [← psiEInv_psiE hns hG.1 hG.2, h, psiEInv_psiE hns hG'.1 hG'.2]
  · exact ⟨_, psiEInv_exec hns hos hH.1 hH.2, psiE_psiEInv hH.1 hH.2⟩

/-- The restriction of `Ψ` to the consistent executions: `Exec_asyn(Q') → Exec_asyn(Q̂')`. -/
theorem psiE_bijOn_execM (hns : P.NoSendTo ν) (hos : P.OnlySends ν) :
    Set.BijOn (Graph.psiE m ν ve) {G | ExecM Model.asyn P G}
      {H | ExecM Model.asyn (P.errEnc m ν ve) H} := by
  have eg : ∀ G : Graph Q, (Model.asyn : Model Q).cons G → G.EG :=
    fun _ h => eg_of_wf ((Model.asyn : Model Q).wf _ h)
  refine ⟨fun G hG => ⟨psiE_exec (eg _ hG.2) hG.1, (psiE_cons_iff (eg _ hG.2)).mpr hG.2⟩,
    fun G hG G' hG' h => ?_, fun H hH => ?_⟩
  · rw [← psiEInv_psiE hns (eg _ hG.2) hG.1, h, psiEInv_psiE hns (eg _ hG'.2) hG'.1]
  · obtain ⟨h1, h2⟩ := psiEInv_exec hns hos (eg _ hH.2) hH.1
    have hinv := psiE_psiEInv (eg _ hH.2) hH.1
    refine ⟨_, ⟨h2, (psiE_cons_iff (m := m) (ν := ν) (ve := ve) h1).mp ?_⟩, hinv⟩
    rw [hinv]
    exact hH.2

end Ind

end Must
