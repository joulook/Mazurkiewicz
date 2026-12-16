import Mazurkiewicz.Mixed.Proof.Prefix

/-!
# Mixed: Algorithm 2 (`ProductionSequence`, `GetNext`) with coherence, as a relation

Mirrors `Must/GetNext.lean` (and its use of `Must/Extend.lean`'s `card_le_of_bounded`). The
changes for memory:

* Case 1 is "a **non-revisit** step adds `next(G_s)` and stays below `G_t`" (`StepNR`): a
  non-write with any admissible sources (Must's `OpAdd₀`), or a write at any valid `co`
  position (`nrW`). The result is unique (`case1_unique`: two prefixes of `G_t` with the same
  events are equal).
* Case 2 has two constructors, by the kind of `r₀ = next(G_s)`: a receive whose send `s₀` is
  outside `G_s` (`case2S`, Must's), and a read whose write `w₀` is outside `G_s` (`case2W`).
  The producer is called `p₀`; `G_p = PrefixExtension(G_s, G_t, p₀)`. The write revisit places
  `w₀` in the kept graph `K` at the position `wp` that agrees with `G_t` (`PosAgree`), which is
  unique (`placeAfter_inj`).
* `MaxCompletion` replays with the mixed canonical choices: a replayed write is `co`-last.
* The measure of the second component is the number of **producers** (sends and writes),
  `Graph.Pr` (`producers_lt`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation Graph

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : ModelX Q} {P : Program Q} {tie : Tie Q} {next : Graph Q → Option (Ev Q)}

/-! ### Bounded programs (Must's `Program.Bounded`, `card_le_of_bounded`) -/

/-- No thread performs more than `n` events. -/
def Program.Bounded (P : Program Q) (n : ℕ) : Prop := ∀ t u, n ≤ u.length → P.step t u = none

theorem Graph.Wf.tid_mem_threads {G : Graph Q} (hG : G.Wf) (hE : P.Exec G) {e : Ev Q}
    (he : e ∈ G.events) : e.tid ∈ P.threads := by
  by_contra ht
  have h0 : ∃ y ∈ G.events, y.tid = e.tid ∧ y.idx = 0 := by
    rcases Nat.eq_zero_or_pos e.idx with h | h
    · exact ⟨e, he, rfl, h⟩
    · exact hG.idx_contig e he 0 h
  obtain ⟨y, hy, h1, h2⟩ := h0
  have := hE y hy
  rw [h1, h2] at this
  simp [traceBefore, P.step_none _ ht] at this

/-- Must's `card_le_of_bounded`. -/
theorem card_le_of_bounded {G : Graph Q} (hG : G.Wf) (hE : P.Exec G) {n : ℕ}
    (hb : P.Bounded n) : G.events.card ≤ P.threads.length * n := by
  classical
  have hinj : Set.InjOn (fun x : Ev Q => (x.tid, x.idx)) (G.events : Set (Ev Q)) := by
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    exact hG.idx_inj x hx y hy hxy.1 hxy.2
  have hsub : G.events.image (fun x : Ev Q => (x.tid, x.idx)) ⊆
      P.threads.toFinset ×ˢ Finset.range n := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (hG.tid_mem_threads hE hx),
      Finset.mem_range.mpr ?_⟩
    by_contra hge
    have h1 := hE x hx
    rw [hb x.tid _ (by simpa [traceBefore] using not_lt.mp hge)] at h1
    cases h1
  calc G.events.card = (G.events.image (fun x : Ev Q => (x.tid, x.idx))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (P.threads.toFinset ×ˢ Finset.range n).card := Finset.card_le_card hsub
    _ = P.threads.toFinset.card * n := by rw [Finset.card_product, Finset.card_range]
    _ ≤ P.threads.length * n := Nat.mul_le_mul_right _ (List.toFinset_card_le _)

/-! ### Sequences of algorithmic steps (Must's `StepSeq`) -/

/-- `S` is a sequence of steps of the search for the scheduler `next` from `c`; `c'` is the last
configuration. -/
inductive StepSeqN (M : ModelX Q) (tie : Tie Q) (next : Graph Q → Option (Ev Q)) :
    Config Q → List (Config Q) → Config Q → Prop
  | nil (c : Config Q) : StepSeqN M tie next c [] c
  | cons {c d c' : Config Q} {S : List (Config Q)} :
      StepN M tie next c d → StepSeqN M tie next d S c' → StepSeqN M tie next c (d :: S) c'

/-- `S` is a sequence of algorithmic steps from `c`; `c'` is the last configuration. -/
abbrev StepSeq (M : Model Q) (tie : Tie Q) (P : Program Q) :
    Config Q → List (Config Q) → Config Q → Prop :=
  StepSeqN M.toModelX tie (M.nextP P)

namespace StepSeqN

variable {c c₁ c₂ d : Config Q} {S S₁ S₂ : List (Config Q)}

theorem append (h₁ : StepSeqN M tie next c S₁ c₁) (h₂ : StepSeqN M tie next c₁ S₂ c₂) :
    StepSeqN M tie next c (S₁ ++ S₂) c₂ := by
  induction h₁ with
  | nil => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

theorem single (h : StepN M tie next c d) : StepSeqN M tie next c [d] d := .cons h (.nil d)

theorem reflTransGen (h : StepSeqN M tie next c S c₁) : ReflTransGen (StepN M tie next) c c₁ := by
  induction h with
  | nil => exact .refl
  | cons hs _ ih => exact .head hs ih

/-- An invariant preserved by every step holds along a sequence. -/
theorem preserve {I : Config Q → Prop} (hI : ∀ a b, StepN M tie next a b → I a → I b)
    (h : StepSeqN M tie next c S c₁) (hc : I c) : I c₁ ∧ ∀ d ∈ S, I d := by
  induction h with
  | nil => exact ⟨hc, fun _ h => absurd h List.not_mem_nil⟩
  | cons hs _ ih =>
    obtain ⟨h1, h2⟩ := ih (hI _ _ hs hc)
    refine ⟨h1, fun d hd => ?_⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hI _ _ hs hc
    · exact h2 d hd

theorem reachN (h : StepSeqN M tie next c S c₁) (hc : ReachN M tie next c) :
    ReachN M tie next c₁ :=
  hc.trans h.reflTransGen

end StepSeqN

namespace StepSeq

variable {M : Model Q} {c c₁ : Config Q} {S : List (Config Q)}

theorem inv (h : StepSeq M tie P c S c₁) (hc : c.Inv M P) :
    c₁.Inv M P ∧ ∀ d ∈ S, d.Inv M P :=
  StepSeqN.preserve (I := fun d => d.Inv M P) (fun _ _ hs hd => StepX.inv hs hd) h hc

theorem reachX (h : StepSeq M tie P c S c₁) (hc : ReachX M tie P c) : ReachX M tie P c₁ :=
  StepSeqN.reachN h hc

end StepSeq

theorem ReachX.exists_stepSeq {M : Model Q} {c : Config Q} (h : ReachX M tie P c) :
    ∃ S, StepSeq M tie P Config.init S c := by
  induction h with
  | refl => exact ⟨[], .nil _⟩
  | tail _ hs ih =>
    obtain ⟨S, hS⟩ := ih
    exact ⟨S ++ [_], hS.append (.single hs)⟩

/-! ### `MaxCompletion` with the mixed canonical replay -/

/-- `MaxCompletion(G, A)`: the unique canonical replay of `A` from `G`, `none` otherwise. -/
noncomputable def maxCompletion (tie : Tie Q) (P : Program Q) (G : Graph Q) (A : List (Ev Q)) :
    Option (Graph Q) :=
  haveI := Classical.propDecidable (∃! X, Replay tie P G A X)
  if h : ∃! X, Replay tie P G A X then some h.exists.choose else none

theorem maxCompletion_replay {G X : Graph Q} {A : List (Ev Q)}
    (h : maxCompletion tie P G A = some X) : Replay tie P G A X := by
  unfold maxCompletion at h
  split at h
  · next hu =>
    cases h
    exact hu.exists.choose_spec
  · cases h

theorem maxCompletion_of_unique {G X : Graph Q} {A : List (Ev Q)}
    (hu : ∃! X, Replay tie P G A X) (h : Replay tie P G A X) :
    maxCompletion tie P G A = some X := by
  unfold maxCompletion
  split
  · next hu' => exact congrArg some (hu'.unique hu'.exists.choose_spec h)
  · next hn => exact absurd hu hn

/-! ### Non-revisit steps -/

/-- A non-revisit step adds `next(c)` and appends it to the order. -/
theorem StepNRN.facts {c c' : Config Q} (h : StepNRN M next c c') :
    ∃ e, next c.G = some e ∧ c'.G.events = insert e c.G.events ∧
      c'.order = c.order ++ [e] := by
  rcases h with ⟨e, src, msrc, out, h, rfl⟩ | ⟨e, x, wp, h1, -, -, -, rfl⟩
  · exact ⟨e, h.1, rfl, rfl⟩
  · exact ⟨e, h1, rfl, rfl⟩

/-- Case 1 has at most one result. -/
theorem case1_unique {c c₁ c₂ : Config Q} {Gt : Graph Q} (h₁ : StepNRN M next c c₁)
    (h₂ : StepNRN M next c c₂) (hp₁ : Pfx M P c₁.G Gt) (hp₂ : Pfx M P c₂.G Gt) : c₁ = c₂ := by
  obtain ⟨e₁, hn₁, he₁, ho₁⟩ := h₁.facts
  obtain ⟨e₂, hn₂, he₂, ho₂⟩ := h₂.facts
  rw [hn₁] at hn₂
  cases hn₂
  have hG : c₁.G = c₂.G := hp₁.eq_of_events_eq hp₂ (he₁.trans he₂.symm)
  cases c₁
  cases c₂
  simp only at hG ho₁ ho₂
  rw [hG, ho₁, ho₂]

/-! ### The position of a revisiting write -/

/-- `wp` places `w` in `L` as `w` stands in `l`. -/
def PosAgree (L : List (Ev Q)) (w : Ev Q) (wp : MSrc Q) (l : List (Ev Q)) : Prop :=
  (match wp with | .init => True | .w p => p ∈ L) ∧ placeAfter L w wp = l

/-- The position is unique (Trust's `List.insertAfter_inj`, `List.cons_ne_insertAfter`). -/
theorem PosAgree.unique {L l : List (Ev Q)} {w : Ev Q} (hw : w ∉ L) {wp wp' : MSrc Q}
    (h : PosAgree L w wp l) (h' : PosAgree L w wp' l) : wp = wp' := by
  obtain ⟨hv, he⟩ := h
  obtain ⟨hv', he'⟩ := h'
  rw [← he'] at he
  cases wp with
  | init =>
    cases wp' with
    | init => rfl
    | w p' => exact absurd he (List.cons_ne_insertAfter hv' hw)
  | w p =>
    cases wp' with
    | init => exact absurd he.symm (List.cons_ne_insertAfter hv hw)
    | w p' => rw [List.insertAfter_inj hv hv' hw he]

/-- The kept graph of the revisit of `r` by `e` in `H` (`K = H \ (D ∪ {e})`). -/
noncomputable def keptG (H : Config Q) (r e : Ev Q) : Graph Q :=
  H.G.remove (insert e (H.del r e))

/-! ### `availPrefix` (Definition A.6) and the loop test -/

open Classical in
/-- The events of `G` that are, or are causally before, an event of thread `t`. -/
noncomputable def Graph.availSet (G : Graph Q) (t : Tid) : Finset (Ev Q) :=
  G.events.filter (fun a => ∃ x ∈ G.events, x.tid = t ∧ (a = x ∨ G.porf a x))

/-- `availPrefix(G, e)` (Definition A.6). -/
noncomputable def availPrefix (G : Graph Q) (e : Ev Q) : Graph Q := G.restrict (G.availSet e.tid)

/-- The test of line 16 with the producer `p₀`. -/
def LoopTest (M : ModelX Q) (P : Program Q) (Gp : Graph Q) (p₀ : Ev Q) (G : Graph Q) (e : Ev Q) :
    Prop :=
  Pfx M P (availPrefix G e) Gp ∧ (e ∈ Gp.events ∨ e = p₀)

/-! ### Algorithm 2 -/

/-- The tasks of Algorithm 2 (Must's `Task`). -/
inductive Task (Q : Type)
  | call (c : Config Q) (Gt : Graph Q)
  | loop (Gp : Graph Q) (p₀ : Ev Q) (c : Config Q) (A : List (Ev Q))

/-- Algorithm 2's `GetNext`, mixed, for the scheduler `next` (see the module docstring). -/
inductive GetNextN (M : ModelX Q) (tie : Tie Q) (P : Program Q) (next : Graph Q → Option (Ev Q)) :
    Task Q → List (Config Q) → Config Q → Prop
  /-- line 9: a non-revisit step adding `next(G_s)` stays below `G_t` -/
  | case1 {c c' : Config Q} {Gt : Graph Q} :
      StepNRN M next c c' → Pfx M P c'.G Gt → GetNextN M tie P next (.call c Gt) [c'] c'
  /-- case 2 for a receive `r₀` whose send `s₀` (in `G_t`) is not in `G_s` -/
  | case2S {c : Config Q} {Gt : Graph Q} {r₀ s₀ : Ev Q} {S : List (Config Q)} {c₁ : Config Q} :
      next c.G = some r₀ → (¬ ∃ c', StepNRN M next c c' ∧ Pfx M P c'.G Gt) → r₀.IsRecv →
      Gt.rf r₀ = some (.snd s₀) →
      GetNextN M tie P next (.loop (prefixExt c.G Gt s₀) s₀ c []) S c₁ →
      GetNextN M tie P next (.call c Gt) (S ++ [(c₁.add s₀ none none none).revisitCfgS r₀ s₀])
        ((c₁.add s₀ none none none).revisitCfgS r₀ s₀)
  /-- case 2 for a read `r₀` whose write `w₀` (in `G_t`) is not in `G_s`; `w₀` is placed in the
  kept graph as in `G_t` -/
  | case2W {c : Config Q} {Gt : Graph Q} {r₀ w₀ : Ev Q} {x : Loc} {wp : MSrc Q}
      {S : List (Config Q)} {c₁ : Config Q} :
      next c.G = some r₀ → (¬ ∃ c', StepNRN M next c c' ∧ Pfx M P c'.G Gt) → r₀.IsRead →
      Gt.mrf r₀ = some (.w w₀) → w₀.IsWriteOf x →
      GetNextN M tie P next (.loop (prefixExt c.G Gt w₀) w₀ c []) S c₁ →
      PosAgree ((keptG (c₁.add w₀ none none none) r₀ w₀).co x) w₀ wp
        ((Gt.co x).filter (fun z => decide (z ∈ insert w₀
          (keptG (c₁.add w₀ none none none) r₀ w₀).events))) →
      GetNextN M tie P next (.call c Gt) (S ++ [(c₁.add w₀ none none none).revisitCfgW r₀ w₀ wp])
        ((c₁.add w₀ none none none).revisitCfgW r₀ w₀ wp)
  /-- line 17: the producer passes the test: break -/
  | brk {Gp : Graph Q} {p₀ : Ev Q} {c : Config Q} {A : List (Ev Q)} :
      next c.G = some p₀ → LoopTest M P Gp p₀ c.G p₀ →
      GetNextN M tie P next (.loop Gp p₀ c A) [] c
  /-- lines 16, 20, 21 -/
  | good {Gp : Graph Q} {p₀ : Ev Q} {c : Config Q} {A : List (Ev Q)} {e : Ev Q} {X : Graph Q}
      {S₁ : List (Config Q)} {c₁ : Config Q} {S₂ : List (Config Q)} {c₂ : Config Q} :
      next c.G = some e → e ≠ p₀ → LoopTest M P Gp p₀ c.G e →
      maxCompletion tie P Gp A = some X →
      GetNextN M tie P next (.call c X) S₁ c₁ → GetNextN M tie P next (.loop Gp p₀ c₁ A) S₂ c₂ →
      GetNextN M tie P next (.loop Gp p₀ c A) (S₁ ++ S₂) c₂
  /-- lines 18–21 -/
  | defer {Gp : Graph Q} {p₀ : Ev Q} {c : Config Q} {A : List (Ev Q)} {e : Ev Q} {X : Graph Q}
      {S₁ : List (Config Q)} {c₁ : Config Q} {S₂ : List (Config Q)} {c₂ : Config Q} :
      next c.G = some e → ¬ LoopTest M P Gp p₀ c.G e →
      maxCompletion tie P Gp (A ++ [e]) = some X →
      GetNextN M tie P next (.call c X) S₁ c₁ → GetNextN M tie P next (.loop Gp p₀ c₁ (A ++ [e])) S₂ c₂ →
      GetNextN M tie P next (.loop Gp p₀ c A) (S₁ ++ S₂) c₂

/-- Algorithm 2's `GetNext` for the scheduler `nextP`. -/
abbrev GetNext (M : Model Q) (tie : Tie Q) (P : Program Q) :
    Task Q → List (Config Q) → Config Q → Prop :=
  GetNextN M.toModelX tie P (M.nextP P)

theorem keptG_not_mem_co {H : Config Q} {r e : Ev Q} (x : Loc) :
    e ∉ (keptG H r e).co x := by
  intro h
  simp only [keptG, Graph.remove, restrict_co, List.mem_filter, decide_eq_true_eq,
    Finset.mem_sdiff, Finset.mem_insert] at h
  simp at h

/-- `GetNext` is functional (Must's `GetNext.det`; no hypothesis). -/
theorem GetNextN.det {t : Task Q} {S₁ S₂ : List (Config Q)} {c₁ c₂ : Config Q}
    (h₁ : GetNextN M tie P next t S₁ c₁) (h₂ : GetNextN M tie P next t S₂ c₂) : S₁ = S₂ ∧ c₁ = c₂ := by
  induction h₁ generalizing S₂ c₂ with
  | case1 hs hpf =>
    cases h₂ with
    | case1 hs' hpf' =>
      obtain rfl := case1_unique hs hs' hpf hpf'
      exact ⟨rfl, rfl⟩
    | case2S _ hnt => exact absurd ⟨_, hs, hpf⟩ hnt
    | case2W _ hnt => exact absurd ⟨_, hs, hpf⟩ hnt
  | case2S hn hnt hR hs _ ih =>
    cases h₂ with
    | case1 hs' hpf' => exact absurd ⟨_, hs', hpf'⟩ hnt
    | case2S hn' _ _ hs' hl' =>
      rw [hn] at hn'
      cases hn'
      rw [hs] at hs'
      cases hs'
      obtain ⟨rfl, rfl⟩ := ih hl'
      exact ⟨rfl, rfl⟩
    | case2W hn' _ hRd =>
      rw [hn] at hn'
      cases hn'
      exact absurd hR hRd.not_isRecv
  | case2W hn hnt hRd hs hx _ hpa ih =>
    cases h₂ with
    | case1 hs' hpf' => exact absurd ⟨_, hs', hpf'⟩ hnt
    | case2S hn' _ hR =>
      rw [hn] at hn'
      cases hn'
      exact absurd hR hRd.not_isRecv
    | case2W hn' _ _ hs' hx' hl' hpa' =>
      rw [hn] at hn'
      cases hn'
      rw [hs] at hs'
      cases hs'
      obtain ⟨rfl, rfl⟩ := ih hl'
      rw [hx.loc_eq hx'] at hpa
      obtain rfl := hpa.unique (keptG_not_mem_co _) hpa'
      exact ⟨rfl, rfl⟩
  | brk hn ht =>
    cases h₂ with
    | brk => exact ⟨rfl, rfl⟩
    | good hn' hne =>
      rw [hn] at hn'
      cases hn'
      exact absurd rfl hne
    | defer hn' hnt =>
      rw [hn] at hn'
      cases hn'
      exact absurd ht hnt
  | good hn hne ht hX _ _ ih₁ ih₂ =>
    cases h₂ with
    | brk hn' =>
      rw [hn] at hn'
      cases hn'
      exact absurd rfl hne
    | good hn' _ _ hX' h₁' h₂' =>
      rw [hn] at hn'
      cases hn'
      rw [hX] at hX'
      cases hX'
      obtain ⟨rfl, rfl⟩ := ih₁ h₁'
      obtain ⟨rfl, rfl⟩ := ih₂ h₂'
      exact ⟨rfl, rfl⟩
    | defer hn' hnt =>
      rw [hn] at hn'
      cases hn'
      exact absurd ht hnt
  | defer hn hnt hX _ _ ih₁ ih₂ =>
    cases h₂ with
    | brk hn' ht =>
      rw [hn] at hn'
      cases hn'
      exact absurd ht hnt
    | good hn' _ ht =>
      rw [hn] at hn'
      cases hn'
      exact absurd ht hnt
    | defer hn' _ hX' h₁' h₂' =>
      rw [hn] at hn'
      cases hn'
      rw [hX] at hX'
      cases hX'
      obtain ⟨rfl, rfl⟩ := ih₁ h₁'
      obtain ⟨rfl, rfl⟩ := ih₂ h₂'
      exact ⟨rfl, rfl⟩

/-- `ProductionSequence(G_f)` (lines 1–7). -/
inductive ProdSeqN (M : ModelX Q) (tie : Tie Q) (P : Program Q) (next : Graph Q → Option (Ev Q))
    (Gf : Graph Q) :
    Config Q → List (Config Q) → Config Q → Prop
  | done {c : Config Q} : c.G = Gf → ProdSeqN M tie P next Gf c [] c
  | step {c : Config Q} {S₁ : List (Config Q)} {c₁ : Config Q} {S₂ : List (Config Q)}
      {c₂ : Config Q} :
      c.G ≠ Gf → GetNextN M tie P next (.call c Gf) S₁ c₁ → ProdSeqN M tie P next Gf c₁ S₂ c₂ →
      ProdSeqN M tie P next Gf c (S₁ ++ S₂) c₂

/-- `ProductionSequence(G_f)` for the scheduler `nextP`. -/
abbrev ProdSeq (M : Model Q) (tie : Tie Q) (P : Program Q) (Gf : Graph Q) :
    Config Q → List (Config Q) → Config Q → Prop :=
  ProdSeqN M.toModelX tie P (M.nextP P) Gf

theorem ProdSeqN.det {Gf : Graph Q} {c : Config Q} {S₁ S₂ : List (Config Q)} {c₁ c₂ : Config Q}
    (h₁ : ProdSeqN M tie P next Gf c S₁ c₁) (h₂ : ProdSeqN M tie P next Gf c S₂ c₂) :
    S₁ = S₂ ∧ c₁ = c₂ := by
  induction h₁ generalizing S₂ c₂ with
  | done h =>
    cases h₂ with
    | done => exact ⟨rfl, rfl⟩
    | step hne => exact absurd h hne
  | step hne hg _ ih =>
    cases h₂ with
    | done h => exact absurd h hne
    | step _ hg' hp' =>
      obtain ⟨rfl, rfl⟩ := hg.det hg'
      obtain ⟨rfl, rfl⟩ := ih hp'
      exact ⟨rfl, rfl⟩

/-! ### The producer measure -/

open Classical in
/-- The producers of `G`: its sends and writes. -/
noncomputable def Graph.Pr (G : Graph Q) : Finset (Ev Q) :=
  G.events.filter (fun e => e.IsSend ∨ e.IsWrite)

theorem Graph.mem_Pr {G : Graph Q} {e : Ev Q} : e ∈ G.Pr ↔ e ∈ G.events ∧ (e.IsSend ∨ e.IsWrite) := by
  classical
  unfold Graph.Pr
  rw [Finset.mem_filter]

/-- **`producers_lt`** (Must's `sends_lt`, A.16 ⟨5⟩3 with writes): a graph whose events are
those of `G_p = PrefixExtension(G_s, G_t, p₀)` and the consumer `r₀` (a receive or a read) has
strictly fewer producers than `G_t`, as `G_p` lacks the producer `p₀ ∈ G_t`. -/
theorem producers_lt {Gs Gt X₁ : Graph Q} (hp : Pfx M P Gs Gt) {r₀ p₀ : Ev Q}
    (hr₀ : r₀.IsRecv ∨ r₀.IsRead) (hp₀ : p₀ ∈ Gt.events) (hp₀k : p₀.IsSend ∨ p₀.IsWrite)
    (hp₀s : p₀ ∉ Gs.events) (hX₁ : X₁.events = insert r₀ (prefixExt Gs Gt p₀).events) :
    X₁.Pr.card < Gt.Pr.card := by
  have hnp : ¬ (r₀.IsSend ∨ r₀.IsWrite) := by
    rintro (h | h)
    · rcases hr₀ with h' | h'
      · exact h.not_isRecv h'
      · exact h'.not_isSend h
    · rcases hr₀ with h' | h'
      · exact h.not_isRecv h'
      · exact h'.not_isWrite h
  have hsub : X₁.Pr ⊆ Gt.Pr := fun x hx => by
    rw [mem_Pr] at hx ⊢
    refine ⟨?_, hx.2⟩
    rw [hX₁, Finset.mem_insert] at hx
    rcases hx.1 with rfl | h
    · exact absurd hx.2 hnp
    · exact (hp.prefixExt_right p₀).events_subset h
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => ?_⟩)
  have h : p₀ ∈ Gt.Pr := mem_Pr.mpr ⟨hp₀, hp₀k⟩
  rw [← heq, mem_Pr, hX₁, Finset.mem_insert] at h
  rcases h.1 with rfl | h'
  · exact hnp hp₀k
  · exact prefixExt_not_mem hp.wf' hp₀s h'

end Mixed.Pf
