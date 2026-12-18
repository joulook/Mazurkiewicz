import Mazurkiewicz.Induction.Check

/-!
# The worked example: monotone reads of the reader/writer program

`induction-popl`, ex:rw-fix, ex:mono (`bridge.tex`) and ex:mono-enum
(`dpor.tex`).

The program `P^rw`: one thread writes `1` to a location forever, one thread
reads it forever. It is unbounded, and it has infinitely many reachable
graphs. The property `Bad^mono`: a read that returns `1` is followed by a read
that returns `0`.

`mono_safe`: `P^rw` is safe for `Bad^mono` under SC, for executions of every
length. The proof is `check_sound` applied to the result of running `Check`
with the verified explorer of TruSt (`mono_check`: the verdict is `true`
after 12 evaluations of `f`, as in ex:mono-enum). `mono_check` is proved by
evaluation in the kernel (`decide +kernel`), not by `native_decide`.

How the text is read here.

* Threads `1`, `2` of the paper are `0`, `1`; the location `x` is `0`.
* `Bad^mono` and the abstraction are defined on the trace of the reader (the
  list of the values returned by its reads, def:trace) instead of on pairs
  of read events.
* `α(G) = (mem_G(x), seen(G), bad(G))` with values in `Val × Bool × Bool`.
* `f` is the formula of ex:mono for `b ⊙ H`, computed from the graph `H`
  (`fM`, with the computable `traceC`).
* The two negative examples of ex:mono are checked too: the set without
  `(1,1,0)` and the set with the unrealised `(0,1,0)` are rejected. The
  first is not 2-inductive (`mono_not_kinductive_wrong`); the second is
  2-inductive (`mono_kinductive_unrealised`), since `(0,1,0)` is not realised
  (`mono_not_realised`). `B` is realised (`mono_realised`) and 2-inductive
  (`mono_kinductive`).
-/

namespace Trust

section KInd

open Program

variable {P : Program} {A' : Type}

/-- Under the hypotheses below, including a nonempty thread list (the case
that `check_sound_of_complete` treats separately), an accepting run of
`Check` with a complete enumerator establishes that `B` is `K`-inductive
(def:kinductive). This is the second half of the proof of
`check_sound_of_complete`, as a statement; `1 ≤ K` is not needed. -/
theorem kinductive_of_check [DecidableEq A'] {E : Enumerator} (hE : E.Complete)
    (Abs : Abstraction P A') (hne : P.threads ≠ []) {Bad : Set Graph} {abad : A' → Bool}
    (hdet : Abs.Determines Bad {a | abad a = true}) (hext : ExtClosed P Bad)
    {B : List A'} (hinit : Abs.α (Graph.init P.mem) ∈ B) (hdisj : ∀ b ∈ B, abad b = false)
    {K : ℕ} (f : A' → Graph → A')
    (hf : ∀ G, ExecSC P G → Abs.α G ∈ B →
      ∀ H, GReach (P.residual G.trace G.memOf) SC H → H.size ≤ K + 1 →
        f (Abs.α G) H = Abs.α (G.comp H))
    (hacc : (Check E P B abad Abs.u Abs.μ f K).1 = true) :
    Abs.KInductive {a | abad a = true} {a | a ∈ B} K := by
  have hall : (checkItems E P B Abs.u Abs.μ K).all
      (fun x => checkOK B abad f K x.1 x.2.2) = true := by
    rw [← check_fst]
    exact hacc
  refine ⟨hinit, fun G hG hα => ?_⟩
  have hα' : Abs.α G ∈ B := hα
  refine (Abs.stepOK_iff_full hne hdet hext (fun b hb h => ?_) hG).mpr ?_
  · have hb' : b ∈ B := hb
    have h' : abad b = true := h
    rw [hdisj b hb'] at h'
    cases h'
  · intro κ hκ F hF
    have hreach : GReach (P.residual G.trace G.memOf) SC F :=
      (cover_prefix (Q := P.residual G.trace G.memOf) hκ hF hF.1.1.isPrefixOf_refl).1
    have hsz : F.size ≤ K + 1 :=
      size_le_of_exec_trunc (Q := P.residual G.trace G.memOf) hκ hF.1
    rw [← Abs.res_eq hG] at hF
    have hin := checkItems_complete hE hα' hκ hF
    have hok : checkOK B abad f K (Abs.α G) F = true := List.all_eq_true.mp hall _ hin
    unfold checkOK at hok
    rw [hf G hG hα' F hreach hsz] at hok
    refine ⟨fun h => ?_, fun h hb => ?_⟩
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)] at hok
      exact of_decide_eq_true hok
    · have hne' : ¬ F.size = K + 1 := by omega
      have hb' : abad (Abs.α (G.comp F)) = true := hb
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne'), hb'] at hok
      cases hok

/-- A `1`-inductive set contains the abstraction of every execution. -/
theorem Abstraction.mem_of_kinductive_one (Abs : Abstraction P A') {Abad B : Set A'}
    (hB : Abs.KInductive Abad B 1) {G : Graph} (hG : ExecSC P G) : Abs.α G ∈ B := by
  obtain ⟨τ, -, hτ⟩ := greach_iff_msteps.mp (greach_iff.mpr hG)
  induction τ generalizing G with
  | nil =>
    have : G = Graph.init P.mem := hτ
    subst this
    exact hB.1
  | cons t τ ih =>
    obtain ⟨G₁, h₁, hs⟩ := hτ
    have hG₁ : ExecSC P G₁ :=
      MSteps.execSC (P := P)
        (⟨Graph.init_wf _, exec_init P, SC.cons_init _⟩ : ExecSC P (Graph.init P.mem)) h₁
    have hα₁ := ih hG₁ h₁
    obtain ⟨H, hH, hsz, rfl⟩ := msteps_decomp hG₁ (τ := [t]) ⟨G₁, rfl, hs⟩
    exact (hB.2 G₁ hG₁ hα₁ H hH).1 hsz

end KInd

namespace Mono

/-- The reader/writer program `P^rw` (ex:rw-fix): thread `0` writes `1` to the
location `0` forever, thread `1` reads the location `0` forever. -/
def rw : Program where
  threads := [0, 1]
  threads_nodup := by decide
  step := fun t _ =>
    match t with
    | 0 => some (.write 0 1)
    | 1 => some (.read 0)
    | _ => none
  mem := fun _ => 0
  step_none := by
    intro t ht
    match t with
    | 0 | 1 => simp at ht
    | _ + 2 => rfl

/-- Some read returned `1`. -/
def seenL (l : List (Option Val)) : Bool := l.any (fun v => v == some 1)

/-- Some read returned `0`. -/
def zeroL (l : List (Option Val)) : Bool := l.any (fun v => v == some 0)

/-- A read that returned `1` is followed by a read that returned `0`. -/
def badL : List (Option Val) → Bool
  | [] => false
  | v :: l => (v == some 1 && zeroL l) || badL l

/-- The values returned by the reads of thread `1`, computed. -/
def traceC (H : Graph) : List (Option Val) :=
  (List.range (H.cnt 1)).map (fun i => H.ret ⟨1, i, .read 0⟩)

abbrev A := Val × Bool × Bool

def uM (_ : A) (_ : Tid) : List (Option Val) := []

def μM (b : A) : Loc → Val := fun x => if x = 0 then b.1 else 0

def fM (b : A) (H : Graph) : A :=
  (H.memOf 0, b.2.1 || seenL (traceC H),
    b.2.2 || badL (traceC H) || (b.2.1 && zeroL (traceC H)))

def abadM (b : A) : Bool := b.2.2

def BM : List A := [(0, false, false), (1, false, false), (1, true, false)]

/-! ### Lists of returned values -/

theorem seenL_append (l₁ l₂ : List (Option Val)) :
    seenL (l₁ ++ l₂) = (seenL l₁ || seenL l₂) := List.any_append

theorem zeroL_append (l₁ l₂ : List (Option Val)) :
    zeroL (l₁ ++ l₂) = (zeroL l₁ || zeroL l₂) := List.any_append

theorem badL_append (l₁ l₂ : List (Option Val)) :
    badL (l₁ ++ l₂) = (badL l₁ || badL l₂ || (seenL l₁ && zeroL l₂)) := by
  induction l₁ with
  | nil => simp [badL, seenL]
  | cons v l ih =>
    have h1 : seenL (v :: l) = ((v == some 1) || seenL l) := List.any_cons
    rw [List.cons_append, badL, badL, ih, zeroL_append, h1]
    generalize (v == some 1) = a
    generalize zeroL l = b
    generalize zeroL l₂ = c
    generalize badL l = d
    generalize badL l₂ = e
    generalize seenL l = s
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases s <;> rfl

/-! ### Executions of programs that step like `P^rw` -/

theorem rw_step_ge (t : Tid) (u : List (Option Val)) (ht : t ∉ rw.threads) :
    rw.step t u = none := by
  match t with
  | 0 | 1 => simp [rw] at ht
  | _ + 2 => rfl

/-- A residual program of `P^rw` steps like `P^rw`. -/
theorem residual_step (u : Tid → List (Option Val)) (μ : Loc → Val) (t : Tid)
    (x : List (Option Val)) : (rw.residual u μ).step t x = rw.step t x := by
  change (if t ∈ rw.threads then rw.step t (u t ++ x) else none) = rw.step t x
  by_cases ht : t ∈ rw.threads
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
    rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ht), rw_step_ge t x ht]

/-- The events of an execution: writes of `1` to `0` by thread `0`, reads of
`0` by thread `1`. -/
theorem act_of_exec {Q : Program} (hQ : ∀ t u, Q.step t u = rw.step t u) {G : Graph}
    (hE : Q.Exec G) {e : TEv} (he : e ∈ G.events) :
    (e.tid = 0 ∧ e.act = .write 0 1) ∨ (e.tid = 1 ∧ e.act = .read 0) := by
  have h := hE.2 e he
  rw [hQ] at h
  obtain ⟨t, i, a⟩ := e
  match t with
  | 0 => exact Or.inl ⟨rfl, (Option.some.inj h).symm⟩
  | 1 => exact Or.inr ⟨rfl, (Option.some.inj h).symm⟩
  | _ + 2 => cases h

/-- Only the location `0` is written. -/
theorem memOf_of_ne {Q : Program} (hQ : ∀ t u, Q.step t u = rw.step t u) {G : Graph}
    (hG : G.Wf) (hE : Q.Exec G) {x : Loc} (hx : x ≠ 0) : G.memOf x = G.mem x := by
  have hco : G.co x = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr (fun e he => ?_)
    obtain ⟨hev, v, hv⟩ := (hG.co_mem x e).mp he
    rcases act_of_exec hQ hE hev with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h] at hv
      exact hx (Act.write.inj hv).1.symm
    · rw [h] at hv
      cases hv
  unfold Graph.memOf Graph.maxWrite
  rw [hco]
  rfl

/-- The computed list of returned values is the trace of the reader. -/
theorem traceC_eq {Q : Program} (hQ : ∀ t u, Q.step t u = rw.step t u) {G : Graph}
    (hG : G.Wf) (hE : Q.Exec G) : traceC G = G.trace 1 := by
  unfold traceC Graph.trace Graph.traceBefore
  refine List.map_congr_left (fun i hi => ?_)
  obtain ⟨q, hq, ht, hidx⟩ := (hG.exists_idx_iff 1 i).mpr (List.mem_range.mp hi)
  have hev := hG.evAt_eq_some hq
  rw [ht, hidx] at hev
  rw [hev]
  rcases act_of_exec hQ hE hq with ⟨h, -⟩ | ⟨-, h⟩
  · rw [ht] at h
    cases h
  · obtain ⟨t, j, a⟩ := q
    simp only at ht hidx h
    subst ht hidx h
    rfl

/-- The trace of a thread in a prefix is an initial segment of its trace. -/
theorem trace_of_isPrefixOf {G G' : Graph} (hG' : G'.Wf) (hp : G.IsPrefixOf G') (t : Tid) :
    ∃ l, G'.trace t = G.trace t ++ l := by
  have hG := hG'.of_isPrefixOf hp
  obtain ⟨s, hcl, rfl⟩ := hp
  have hi : (G'.restrict s).cnt t ≤ G'.cnt t :=
    Finset.card_le_card (Finset.filter_subset_filter _ Finset.inter_subset_left)
  have hkeep : ∀ q ∈ G'.events, q.tid = t → q.idx < (G'.restrict s).cnt t →
      q ∈ G'.events ∩ s := by
    intro q hq ht hlt
    obtain ⟨q₀, hq₀, ht₀, hi₀⟩ := (hG.exists_idx_iff t q.idx).mpr hlt
    have hq₀' : q₀ ∈ G'.events ∩ s := hq₀
    have := hG'.idx_inj q₀ (Finset.mem_inter.mp hq₀').1 q hq (ht₀.trans ht.symm) hi₀
    exact this ▸ hq₀'
  have htr : (G'.restrict s).trace t = G'.traceBefore t ((G'.restrict s).cnt t) :=
    Graph.traceBefore_restrict_of_keep hG' hi
      (fun q hq ht hlt => (Finset.mem_inter.mp (hkeep q hq ht hlt)).2)
      (fun q hq ht hlt w hw => Graph.evSet_mono Finset.inter_subset_right
        (hcl (Or.inr ⟨q, rfl, hq, hw⟩) (hkeep q hq ht hlt)))
  rw [htr, Graph.traceBefore_eq_take G' t hi]
  exact ⟨(G'.trace t).drop ((G'.restrict s).cnt t), (List.take_append_drop _ _).symm⟩

/-! ### The property, the abstraction, the hypotheses of `check_sound` -/

/-- `Bad^mono` (ex:mono). -/
def BadMono : Set Graph := {G | badL (G.trace 1) = true}

/-- The abstraction `α(G) = (mem_G(x), seen(G), bad(G))` of ex:mono. -/
noncomputable def absM : Abstraction rw A where
  α := fun G => (G.memOf 0, seenL (G.trace 1), badL (G.trace 1))
  u := uM
  μ := μM
  hconf := by
    intro G hG
    refine ⟨fun t _ x => rfl, ?_⟩
    funext x
    by_cases hx : x = 0
    · subst hx
      rfl
    · rw [memOf_of_ne (fun _ _ => rfl) hG.1 hG.2.1 hx, hG.2.1.1]
      simp [μM, hx, rw]

/-- `Bad^mono` is `α`-determined by `Abad = {(m, σ, 1)}`. -/
theorem absM_determines : absM.Determines BadMono {a | abadM a = true} :=
  fun _ _ => Iff.rfl

/-- `Bad^mono` is extension-closed. -/
theorem badMono_extClosed : ExtClosed rw BadMono := by
  intro G G' _ hG' hbad hp
  obtain ⟨l, hl⟩ := trace_of_isPrefixOf hG'.1 hp 1
  change badL (G'.trace 1) = true
  have hb : badL (G.trace 1) = true := hbad
  rw [hl, badL_append, hb]
  rfl

/-- The formula of ex:mono for `b ⊙ H`. -/
theorem fM_eq {G H : Graph} (hG : ExecSC rw G)
    (hH : GReach (rw.residual G.trace G.memOf) SC H) :
    fM (absM.α G) H = absM.α (G.comp H) := by
  have hHE := greach_iff.mp hH
  obtain ⟨-, -, -, htr, -, hmem⟩ := Graph.comp_facts hG.1 hHE.1 hHE.2.1.1
  have htc := traceC_eq (residual_step G.trace G.memOf) hHE.1 hHE.2.1
  change (H.memOf 0, seenL (G.trace 1) || seenL (traceC H),
    badL (G.trace 1) || badL (traceC H) || (seenL (G.trace 1) && zeroL (traceC H))) =
    ((G.comp H).memOf 0, seenL ((G.comp H).trace 1), badL ((G.comp H).trace 1))
  rw [htc, htr, hmem, seenL_append, badL_append]

/-- The abstraction is compositional (ex:mono). -/
theorem absM_compositional : absM.Compositional := by
  intro G₁ G₂ hG₁ hG₂ h H hH
  have hres : rw.residual G₁.trace G₁.memOf = rw.residual G₂.trace G₂.memOf := by
    rw [← absM.res_eq hG₁, ← absM.res_eq hG₂, h]
  rw [← fM_eq hG₁ hH, ← fM_eq hG₂ (hres ▸ hH), h]

/-! ### Running `Check` -/

/-- `Check` with the explorer accepts `B` for `K = 2`, after 12 evaluations of
`f` (ex:mono-enum). Proved by evaluation in the kernel. -/
theorem mono_check : Check exploreC rw BM abadM uM μM fM 2 = (true, 12) := by
  decide +kernel

/-- `P^rw` is safe for `Bad^mono` under SC: no execution, of any length, has a
read that returns `1` followed by a read that returns `0`. -/
theorem mono_safe : Safe rw SC BadMono := by
  refine check_sound absM absM_determines badMono_extClosed (B := BM) (K := 2) ?_
    (by decide) (by decide) fM (fun G hG _ H hH _ => fM_eq hG hH) ?_
  · change (((Graph.init rw.mem).memOf 0, seenL ((Graph.init rw.mem).trace 1),
      badL ((Graph.init rw.mem).trace 1)) : A) ∈ BM
    rw [Graph.trace_init]
    decide
  · change (Check exploreC rw BM abadM uM μM fM 2).1 = true
    rw [mono_check]

/-- The same through the form with the paper's hypotheses. -/
theorem mono_safe_paper : Safe rw SC BadMono := by
  refine check_sound_paper absM absM_compositional absM_determines badMono_extClosed
    (B := BM) (K := 2) ?_ (by decide) (by decide) fM (fun G hG _ H hH _ => fM_eq hG hH) ?_
  · change (((Graph.init rw.mem).memOf 0, seenL ((Graph.init rw.mem).trace 1),
      badL ((Graph.init rw.mem).trace 1)) : A) ∈ BM
    rw [Graph.trace_init]
    decide
  · change (Check exploreC rw BM abadM uM μM fM 2).1 = true
    rw [mono_check]

/-- "A wrong set is rejected" (ex:mono): without `(1,1,0)` the check fails.
(That this set is not 2-inductive is `mono_not_kinductive_wrong`.) -/
theorem mono_reject_wrong :
    (Check exploreC rw [(0, false, false), (1, false, false)] abadM uM μM fM 2).1 = false := by
  decide +kernel

/-- "A spurious failure at an unrealised value" (ex:mono): with `(0,1,0)`
added, the check fails. (The set is 2-inductive,
`mono_kinductive_unrealised`: the rejection is the incompleteness of
rem:scope (ii).) -/
theorem mono_reject_unrealised :
    (Check exploreC rw ((0, true, false) :: BM) abadM uM μM fM 2).1 = false := by
  decide +kernel

/-- Both threads of `P^rw` have one local state; so it has finitely many
reachable configurations (cor:op (3), rem:forgets), although it has
infinitely many reachable graphs. -/
theorem rw_opReach_finite : {c | OpReach rw c}.Finite := by
  refine opReach_finite rw (fun t _ => ?_)
  have : Subsingleton (St (rw.step t)) := by
    refine ⟨fun s s' => ?_⟩
    refine Quotient.inductionOn₂ s s' (fun u u' => ?_)
    exact St.mk_eq_mk.mpr (fun _ => rfl)
  exact Finite.of_subsingleton

/-! ### The claims of ex:mono as statements about `KInductive` and `Realised`

`absM.KInductive` is def:kinductive and `absM.Realised` is def:abstraction
(`Induction/KInductive.lean`); `Abad = {(m, σ, 1)}` is `{a | abadM a = true}`
and a list `B` is read as the set `{a | a ∈ B}`. -/

theorem absM_init : absM.α (Graph.init rw.mem) = ((0, false, false) : A) := by
  change (((Graph.init rw.mem).memOf 0, seenL ((Graph.init rw.mem).trace 1),
    badL ((Graph.init rw.mem).trace 1)) : A) = _
  rw [Graph.trace_init]
  decide

/-- If every truncation budget is at most the explorer bound `n`, every graph
listed by the explorer for the truncation is an execution of `P^rw`. -/
theorem execSC_of_explore {κ : Tid → ℕ} {n : ℕ} (hκ : ∀ t, κ t ≤ n) {F : Graph}
    (hF : F ∈ exploreC (rw.trunc κ) n) : ExecSC rw F := by
  obtain ⟨⟨hW, hE, hc⟩, -⟩ := exploreC_sound _ n (Program.trunc_bounded hκ) F hF
  exact ⟨hW, ((Program.exec_trunc_iff hW κ).mp hE).1, hc⟩

/-- On executions, `α` is computed by `traceC`. -/
theorem absM_α_eq {F : Graph} (hF : ExecSC rw F) :
    absM.α F = ((F.memOf 0, seenL (traceC F), badL (traceC F)) : A) := by
  change ((F.memOf 0, seenL (F.trace 1), badL (F.trace 1)) : A) = _
  rw [traceC_eq (fun _ _ => rfl) hF.1 hF.2.1]

/-- ex:mono: "All three elements of `B` are realised: by `G_init`, `val(W)` and
`val(WR)`." The witnesses: the initial graph; the full execution of `P^rw`
truncated to one write and no read; the full execution of `P^rw` truncated to
one event per thread whose read returns `1` (it is `val(WR)`). -/
theorem mono_realised : ∀ b ∈ BM, absM.Realised b := by
  intro b hb
  simp only [BM, List.mem_cons, List.mem_nil_iff, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · exact ⟨Graph.init rw.mem, ⟨Graph.init_wf _, Program.exec_init rw, SC.cons_init _⟩, absM_init⟩
  · obtain ⟨F, hF, hb⟩ : ∃ F ∈ exploreC (rw.trunc (fun t => if t = 0 then 1 else 0)) 1,
        ((F.memOf 0, seenL (traceC F), badL (traceC F)) : A) = (1, false, false) := by
      decide +kernel
    have hE := execSC_of_explore (fun t => by split <;> omega) hF
    exact ⟨F, hE, (absM_α_eq hE).trans hb⟩
  · obtain ⟨F, hF, hb⟩ : ∃ F ∈ exploreC (rw.trunc (fun _ => 1)) 1,
        ((F.memOf 0, seenL (traceC F), badL (traceC F)) : A) = (1, true, false) := by
      decide +kernel
    have hE := execSC_of_explore (fun _ => le_refl 1) hF
    exact ⟨F, hE, (absM_α_eq hE).trans hb⟩

/-- ex:mono: "`B ≔ {(0,0,0),(1,0,0),(1,1,0)}` is `2`-inductive", from the
accepting run of `Check` (`mono_check`). -/
theorem mono_kinductive : absM.KInductive {a | abadM a = true} {a | a ∈ BM} 2 :=
  kinductive_of_check exploreC_complete absM (by decide) absM_determines badMono_extClosed
    (by rw [absM_init]; decide) (by decide) fM (fun G hG _ H hH _ => fM_eq hG hH)
    (by
      change (Check exploreC rw BM abadM uM μM fM 2).1 = true
      rw [mono_check])

/-- `B` is also `1`-inductive (a `Check` run for `K = 1`, by evaluation in the
kernel). Not a claim of the paper; used for `mono_reach_mem`. -/
theorem mono_kinductive_one : absM.KInductive {a | abadM a = true} {a | a ∈ BM} 1 :=
  kinductive_of_check exploreC_complete absM (by decide) absM_determines badMono_extClosed
    (by rw [absM_init]; decide) (by decide) fM (fun G hG _ H hH _ => fM_eq hG hH)
    (by decide +kernel)

/-- Every execution of `P^rw` has its abstraction in `B`. -/
theorem mono_reach_mem {G : Graph} (hG : ExecSC rw G) : absM.α G ∈ BM :=
  absM.mem_of_kinductive_one mono_kinductive_one hG

/-- ex:mono: "`(0,1,0)` is not realised". -/
theorem mono_not_realised : ¬ absM.Realised ((0, true, false) : A) := by
  rintro ⟨G, hG, hα⟩
  have h := mono_reach_mem hG
  rw [hα] at h
  exact absurd h (by decide)

/-- ex:mono, "A wrong set is rejected": "`B'' ≔ {(0,0,0),(1,0,0)}` is not
`2`-inductive: `b = (0,0,0)` is realised and `b ⊙ val_0(WR) = (1,1,0) ∉ B''`,
so (K2) fails." The fragment: an execution of `P^rw` with two events (from
the explorer, truncated to one event per thread) whose read returns `1`; by
prop:compose (2) it is `G_init ⊙ H` with `H` of size `3` reachable in the
residual program of `G_init`. -/
theorem mono_not_kinductive_wrong :
    ¬ absM.KInductive {a | abadM a = true}
      {a | a ∈ ([(0, false, false), (1, false, false)] : List A)} 2 := by
  intro hB
  obtain ⟨F, hF, hb, hcard⟩ : ∃ F ∈ exploreC (rw.trunc (fun _ => 1)) 1,
      ((F.memOf 0, seenL (traceC F), badL (traceC F)) : A) = (1, true, false) ∧
        F.events.card = 2 := by
    decide +kernel
  have hE := execSC_of_explore (fun _ => le_refl 1) hF
  obtain ⟨τ, hlen, hτ⟩ := greach_iff_msteps.mp (greach_iff.mpr hE)
  have h0 : ExecSC rw (Graph.init rw.mem) := ⟨Graph.init_wf _, Program.exec_init rw, SC.cons_init _⟩
  obtain ⟨H, hH, hsz, hFH⟩ := msteps_decomp h0 hτ
  have hin := (hB.2 _ h0 (by rw [absM_init]; decide) H hH).1 (by omega)
  rw [← hFH, absM_α_eq hE, hb] at hin
  exact absurd hin (by decide)

/-- ex:mono, "A spurious failure at an unrealised value" and rem:scope (ii):
"`B' ≔ B ∪ {(0,1,0)}` is `2`-inductive, because `(0,1,0)` is not realised".
The proof uses `mono_reach_mem` (no execution has the abstraction
`(0,1,0)`, `mono_not_realised`) and `mono_kinductive`. -/
theorem mono_kinductive_unrealised :
    absM.KInductive {a | abadM a = true} {a | a ∈ ((0, true, false) :: BM)} 2 := by
  obtain ⟨h1, h2⟩ := mono_kinductive
  refine ⟨List.mem_cons_of_mem _ h1, fun G hG _ H hH => ?_⟩
  obtain ⟨hk2, hk3⟩ := h2 G hG (mono_reach_mem hG) H hH
  exact ⟨fun hsz => List.mem_cons_of_mem _ (hk2 hsz), hk3⟩

set_option linter.hashCommand false

-- the compiler agrees with the kernel
#guard Check exploreC rw BM abadM uM μM fM 2 == (true, 12)

end Mono

end Trust
