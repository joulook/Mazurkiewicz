import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Option.Basic

/-!
# Token systems

States, footprints, token systems, steps, runs and refusal supports
(`tla-popl` draft 2, Section 2: Definitions 2.1, 2.2, 2.4, 2.6, 2.7, 2.9, 2.12
and Lemma 2.10).

Relation to the text:

* cells, values and tokens are type variables `C`, `V`, `T`;
* a finite map `Cell ⇀ Val` is a function `C → Option V`; no statement of
  Sections 2 to 5 uses the finiteness of a read map or of a write map;
* an action `⟨τ, ρ, ω⟩` is a structure `Action`, and a footprint `⟨ρ, ω⟩` a
  structure `Footprint`.
-/

namespace Tla

variable {C V T : Type*}

/-- A state: a value for every cell. -/
abbrev State (C V : Type*) := C → V

/-- A partial map from cells to values (text: finite map). -/
abbrev PMap (C V : Type*) := C → Option V

/-- The domain of a partial map. -/
def dom (m : PMap C V) : Set C := {c | ∃ v, m c = some v}

/-- The state `s` agrees with the map `m` (text: `m ⊆ s`). -/
def Agrees (m : PMap C V) (s : State C V) : Prop := ∀ c v, m c = some v → s c = v

/-- The state `s[m]`. -/
def upd (s : State C V) (m : PMap C V) : State C V := fun c => (m c).getD (s c)

theorem mem_dom {m : PMap C V} {c : C} : c ∈ dom m ↔ ∃ v, m c = some v := Iff.rfl

theorem notMem_dom {m : PMap C V} {c : C} : c ∉ dom m ↔ m c = none := by
  constructor
  · intro h
    cases hm : m c with
    | none => rfl
    | some v => exact absurd ⟨v, hm⟩ h
  · rintro h ⟨v, hv⟩
    rw [h] at hv
    cases hv

theorem upd_of_some {s : State C V} {m : PMap C V} {c : C} {v : V} (h : m c = some v) :
    upd s m c = v := by
  simp [upd, h]

theorem upd_of_none {s : State C V} {m : PMap C V} {c : C} (h : m c = none) :
    upd s m c = s c := by
  simp [upd, h]

theorem upd_of_notMem {s : State C V} {m : PMap C V} {c : C} (h : c ∉ dom m) :
    upd s m c = s c :=
  upd_of_none (notMem_dom.mp h)

/-- `s[m]` agrees with `m`. -/
theorem agrees_upd (s : State C V) (m : PMap C V) : Agrees m (upd s m) :=
  fun _ _ h => upd_of_some h

/-- `m ⊆ s` iff `s[m] = s`. -/
theorem agrees_iff_upd_eq {m : PMap C V} {s : State C V} : Agrees m s ↔ upd s m = s := by
  constructor
  · intro h
    funext c
    cases hm : m c with
    | none => exact upd_of_none hm
    | some v => rw [upd_of_some hm, h c v hm]
  · intro h c v hm
    rw [← h, upd_of_some hm]

/-- Agreement depends only on the cells of the domain. -/
theorem Agrees.congr {m : PMap C V} {s s' : State C V} (h : Agrees m s)
    (hs : ∀ c ∈ dom m, s' c = s c) : Agrees m s' :=
  fun c v hm => (hs c ⟨v, hm⟩).trans (h c v hm)

/-- A footprint `⟨ρ, ω⟩`: a read map and a write map (Definition 2.1). -/
@[ext]
structure Footprint (C V : Type*) where
  /-- the read map `ρ` -/
  rd : PMap C V
  /-- the write map `ω` -/
  wr : PMap C V

/-- An action `⟨τ, ρ, ω⟩` (Definition 2.1). -/
@[ext]
structure Action (C V T : Type*) where
  /-- the token -/
  tok : T
  /-- the read map -/
  rd : PMap C V
  /-- the write map -/
  wr : PMap C V

/-- The footprint of an action. -/
def Action.fp (a : Action C V T) : Footprint C V := ⟨a.rd, a.wr⟩

/-- The state after a word of actions from `s`: the writes applied in order.
(Text: `after(s₀, σ)`, defined there for runs only.) -/
def after (s : State C V) : List (Action C V T) → State C V
  | [] => s
  | a :: σ => after (upd s a.wr) σ

@[simp] theorem after_nil (s : State C V) : after s ([] : List (Action C V T)) = s := rfl

@[simp] theorem after_cons (s : State C V) (a : Action C V T) (σ : List (Action C V T)) :
    after s (a :: σ) = after (upd s a.wr) σ := rfl

theorem after_append (s : State C V) (σ σ' : List (Action C V T)) :
    after s (σ ++ σ') = after (after s σ) σ' := by
  induction σ generalizing s with
  | nil => rfl
  | cons a σ ih => simp [ih]

/-- A token system `⟨Tok, I, ev⟩` (Definition 2.2). The fields `fs1` and `fs2`
are footprint soundness. -/
structure System (C V T : Type*) where
  /-- the initial states `I` -/
  init : Set (State C V)
  /-- the evaluation of a token at a state -/
  ev : T → State C V → Option (Footprint C V)
  /-- (FS1): the read map records values of the state -/
  fs1 : ∀ {τ : T} {s : State C V} {f : Footprint C V}, ev τ s = some f → Agrees f.rd s
  /-- (FS2): the read map determines the outcome -/
  fs2 : ∀ {τ : T} {s s' : State C V} {f : Footprint C V},
    ev τ s = some f → Agrees f.rd s' → ev τ s' = some f

namespace System

variable (M : System C V T)

/-- `a` is an action of `M` at `s`: the token of `a` is eligible at `s` with
the footprint of `a` (Definition 2.4). -/
def IsAct (s : State C V) (a : Action C V T) : Prop :=
  M.ev a.tok s = some a.fp ∧ ¬ Agrees a.wr s

/-- The token `τ` is eligible at `s` (Definition 2.4). -/
def Eligible (τ : T) (s : State C V) : Prop := ∃ a : Action C V T, a.tok = τ ∧ M.IsAct s a

/-- The token `τ` is refused at `s` (Definition 2.4). -/
def Refused (τ : T) (s : State C V) : Prop := ¬ M.Eligible τ s

/-- A step `s --a--> s'` (Definition 2.4). -/
def Step (s : State C V) (a : Action C V T) (s' : State C V) : Prop :=
  M.IsAct s a ∧ s' = upd s a.wr

/-- A word of actions is a run from `s` (Definition 2.6). -/
def IsRun (s : State C V) : List (Action C V T) → Prop
  | [] => True
  | a :: σ => M.IsAct s a ∧ IsRun (upd s a.wr) σ

/-- A run is maximal: no token is eligible at its last state (Definition 2.6). -/
def IsMaximal (s : State C V) (σ : List (Action C V T)) : Prop :=
  M.IsRun s σ ∧ ∀ τ, M.Refused τ (after s σ)

/-- `M` is bounded by `n` (Definition 2.7). -/
def BoundedBy (n : ℕ) : Prop :=
  ∀ s ∈ M.init, ∀ σ : List (Action C V T), M.IsRun s σ → σ.length ≤ n

/-- `M` is bounded (Definition 2.7). -/
def Bounded : Prop := ∃ n, M.BoundedBy n

/-- `M` is finitely branching (Definition 2.7). -/
def FinBranching : Prop :=
  M.init.Finite ∧
    ∀ s ∈ M.init, ∀ σ : List (Action C V T), M.IsRun s σ → {τ | M.Eligible τ (after s σ)}.Finite

/-- `D` is a refusal support of `τ` at `s` (Definition 2.9). The text assumes
that `τ` is refused at `s`; here this follows by taking `s' = s`. -/
def IsSupport (τ : T) (s : State C V) (D : Set C) : Prop :=
  ∀ s' : State C V, (∀ c ∈ D, s' c = s c) → M.Refused τ s'

/-- `M` has finite refusal supports (Definition 2.12). -/
def FinSupports : Prop :=
  ∀ (τ : T) (s : State C V), M.Refused τ s → ∃ D : Set C, D.Finite ∧ M.IsSupport τ s D

variable {M}

@[simp] theorem isRun_nil (s : State C V) : M.IsRun s [] := trivial

@[simp] theorem isRun_cons {s : State C V} {a : Action C V T} {σ : List (Action C V T)} :
    M.IsRun s (a :: σ) ↔ M.IsAct s a ∧ M.IsRun (upd s a.wr) σ := Iff.rfl

theorem isRun_append {s : State C V} {σ σ' : List (Action C V T)} :
    M.IsRun s (σ ++ σ') ↔ M.IsRun s σ ∧ M.IsRun (after s σ) σ' := by
  induction σ generalizing s with
  | nil => simp
  | cons a σ ih => simp [ih, and_assoc]

/-- A token has at most one action at a state (remark after Definition 2.4). -/
theorem IsAct.unique {s : State C V} {a a' : Action C V T} (h : M.IsAct s a) (h' : M.IsAct s a')
    (ht : a.tok = a'.tok) : a = a' := by
  have h1 := h.1
  rw [ht, h'.1] at h1
  have h2 : a'.fp = a.fp := Option.some.inj h1
  have hrd : a'.rd = a.rd := congrArg Footprint.rd h2
  have hwr : a'.wr = a.wr := congrArg Footprint.wr h2
  exact Action.ext ht hrd.symm hwr.symm

/-- An action at `s` is an action at every state that agrees with `s` on the
cells it reads and writes. -/
theorem IsAct.congr {s s' : State C V} {a : Action C V T} (h : M.IsAct s a)
    (hs : ∀ c ∈ dom a.rd ∪ dom a.wr, s' c = s c) : M.IsAct s' a := by
  refine ⟨M.fs2 h.1 ((M.fs1 h.1).congr fun c hc => hs c (Or.inl hc)), fun hag => h.2 ?_⟩
  exact hag.congr fun c hc => (hs c (Or.inr hc)).symm

theorem IsSupport.refused {τ : T} {s : State C V} {D : Set C} (h : M.IsSupport τ s D) :
    M.Refused τ s :=
  h s fun _ _ => rfl

/-- Lemma 2.10 (1): the set of all cells is a refusal support. -/
theorem isSupport_univ {τ : T} {s : State C V} (h : M.Refused τ s) :
    M.IsSupport τ s Set.univ := by
  intro s' hs'
  have : s' = s := funext fun c => hs' c trivial
  rw [this]
  exact h

/-- Lemma 2.10 (2): if the evaluation is defined at a state where the token is
refused, the cells of its footprint are a refusal support. -/
theorem isSupport_of_ev {τ : T} {s : State C V} {f : Footprint C V} (h : M.Refused τ s)
    (he : M.ev τ s = some f) : M.IsSupport τ s (dom f.rd ∪ dom f.wr) := by
  intro s' hs' ⟨a, hτ, ha⟩
  subst hτ
  have hev : M.ev a.tok s' = some f :=
    M.fs2 he ((M.fs1 he).congr fun c hc => hs' c (Or.inl hc))
  have hf : a.fp = f := Option.some.inj (ha.1.symm.trans hev)
  have hrd : a.rd = f.rd := congrArg Footprint.rd hf
  have hwr : a.wr = f.wr := congrArg Footprint.wr hf
  refine h ⟨a, rfl, hf ▸ he, fun hag => ha.2 ?_⟩
  exact hag.congr fun c hc => hs' c (Or.inr (hwr ▸ hc))

end System

end Tla
