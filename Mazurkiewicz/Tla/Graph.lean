import Mazurkiewicz.Tla.System
import Mazurkiewicz.Lib.Rel
import Mazurkiewicz.Lib.ListOrder
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter

/-!
# Execution graphs of a token system

Events, execution graphs, their relations, consistency, the final state,
prefixes, linear extensions, and the graph of a run (`tla-popl` draft 2,
Section 3: Definitions 3.1 to 3.6, 3.8 and 3.9).

Representation, and its relation to the text:

* `E` holds the token events; the initialization event `init_s` is implicit,
  and its state is the field `s0`. A source is `Src.init` or a token event;
* `rf e c = some w` when `w` is the source of the read of cell `c` by `e`, and
  `none` outside the domain of the text's function `rf`;
* `co c` lists the token events that write `c`, in the order `co_c`; the
  initialization event is before all of them;
* `Graph.Wf` states the conditions of Definition 3.2, and fixes `rf` and `co`
  outside their domains, so that equal graphs of the text are equal structures;
* the relations are relations on token events. The initialization event has no
  predecessor, so a set that contains it is `hb`-prefix-closed in the sense of
  the text iff its token events are closed under `Graph.base`.

Equality of token events is decided classically: read and write maps are
functions.
-/

noncomputable section

namespace Tla

variable {C V T : Type*}

/-- A token event `⟨τ, i, ρ, ω⟩` (Definition 3.1). -/
@[ext]
structure TEv (C V T : Type*) where
  /-- the token -/
  tok : T
  /-- the index among the events of the token, from `0` -/
  idx : ℕ
  /-- the read map -/
  rd : PMap C V
  /-- the write map -/
  wr : PMap C V

/-- The action of a token event. -/
def TEv.act (e : TEv C V T) : Action C V T := ⟨e.tok, e.rd, e.wr⟩

/-- A source: the initialization event or a token event. -/
inductive Src (C V T : Type*)
  | init
  | ev (e : TEv C V T)

/-- An execution graph (Definition 3.2). -/
@[ext]
structure Graph (C V T : Type*) where
  /-- the state of the initialization event -/
  s0 : State C V
  /-- the token events -/
  E : Finset (TEv C V T)
  /-- the source of each read of a cell -/
  rf : TEv C V T → C → Option (Src C V T)
  /-- the token events that write each cell, in coherence order -/
  co : C → List (TEv C V T)

namespace Graph

variable (G : Graph C V T)

/-- The conditions of Definition 3.2. -/
structure Wf : Prop where
  /-- no two token events have the same token and the same index -/
  idx_inj : ∀ e ∈ G.E, ∀ e' ∈ G.E, e.tok = e'.tok → e.idx = e'.idx → e = e'
  /-- the indices of a token are an initial segment of the natural numbers -/
  idx_dense : ∀ e ∈ G.E, ∀ i < e.idx, ∃ e' ∈ G.E, e'.tok = e.tok ∧ e'.idx = i
  /-- `rf` is defined exactly on the pairs of an event and a cell it reads -/
  rf_dom : ∀ e c, (∃ w, G.rf e c = some w) ↔ e ∈ G.E ∧ c ∈ dom e.rd
  /-- a source writes the cell -/
  rf_src : ∀ e c w, G.rf e c = some (.ev w) → w ∈ G.E ∧ c ∈ dom w.wr
  /-- `co c` has no repetition -/
  co_nodup : ∀ c, (G.co c).Nodup
  /-- `co c` lists exactly the token events that write `c` -/
  co_mem : ∀ c w, w ∈ G.co c ↔ w ∈ G.E ∧ c ∈ dom w.wr

/-- The value at `c` of a source (text: `val_c(w)`; total here, with the
initial value where the text leaves it undefined). -/
def srcVal (c : C) : Src C V T → V
  | .init => G.s0 c
  | .ev w => (w.wr c).getD (G.s0 c)

/-- The last element of a list of token events as a source; the
initialization event for the empty list. -/
def lastSrc (l : List (TEv C V T)) : Src C V T :=
  match l.getLast? with
  | none => .init
  | some w => .ev w

/-- The `co_c`-greatest writer of `c`. -/
def last (c : C) : Src C V T := lastSrc (G.co c)

open Classical in
/-- The immediate `co_c`-predecessor of the event `e` (Definition 3.3). -/
def pred (c : C) (e : TEv C V T) : Src C V T := lastSrc ((G.co c).takeWhile (· ≠ e))

/-- The final state (Definition 3.5). -/
def final : State C V := fun c => G.srcVal c (G.last c)

/-! ### The relations (Definition 3.3) -/

/-- Program order on token events: same token, smaller index. -/
def po (e e' : TEv C V T) : Prop := e ∈ G.E ∧ e' ∈ G.E ∧ e.tok = e'.tok ∧ e.idx < e'.idx

/-- `rf_c` on token events: `w` is the source of the read of `c` by `e`. -/
def rfRel (c : C) (w e : TEv C V T) : Prop := G.rf e c = some (.ev w)

open Classical in
/-- `co_c` on token events. -/
def coRel (c : C) (w w' : TEv C V T) : Prop := (G.co c).Before w w'

open Classical in
/-- `fr_c`: `e` reads `c` from a source that is `co_c`-before `w`, and `e ≠ w`. -/
def frRel (c : C) (e w : TEv C V T) : Prop :=
  e ≠ w ∧ w ∈ G.co c ∧
    (G.rf e c = some .init ∨ ∃ w₀, G.rf e c = some (.ev w₀) ∧ (G.co c).Before w₀ w)

/-- The union of the four relations. -/
def base (e e' : TEv C V T) : Prop :=
  G.po e e' ∨ ∃ c, G.rfRel c e e' ∨ G.coRel c e e' ∨ G.frRel c e e'

/-- Happens-before on token events. -/
def hb : TEv C V T → TEv C V T → Prop := Relation.TransGen G.base

/-! ### Consistency (Definition 3.4) -/

/-- `G` is consistent for the token system `M`. -/
structure Cons (M : System C V T) : Prop where
  /-- (C1): `hb` is irreflexive -/
  c1 : Maz.Acyclic G.base
  /-- (C2): each read returns the value of its source -/
  c2 : ∀ e ∈ G.E, ∀ c v, e.rd c = some v → ∃ w, G.rf e c = some w ∧ G.srcVal c w = v
  /-- (C3): the footprint is one the token produces -/
  c3 : ∀ e ∈ G.E, ∃ s, M.ev e.tok s = some ⟨e.rd, e.wr⟩
  /-- (C4): the event changes the state -/
  c4 : ∀ e ∈ G.E, ∃ c v, e.wr c = some v ∧ G.srcVal c (G.pred c e) ≠ v

/-- An execution graph of the text that is consistent: the conditions of
Definition 3.2 and of Definition 3.4. -/
structure Valid (M : System C V T) : Prop where
  /-- the conditions of Definition 3.2 -/
  wf : G.Wf
  /-- consistency -/
  cons : G.Cons M

/-- A consistent graph is complete: no token is eligible at its final state
(Definition 3.5). -/
def Complete (M : System C V T) : Prop := G.Valid M ∧ ∀ τ, M.Refused τ G.final

/-! ### Restriction and prefix (Definition 3.6) -/

open Classical in
/-- The restriction of `G` to a set of token events. -/
def restrict (D : Finset (TEv C V T)) : Graph C V T where
  s0 := G.s0
  E := D
  rf := fun e c => if e ∈ D then G.rf e c else none
  co := fun c => (G.co c).filter (· ∈ D)

/-- `D` is a set of token events of `G` that is closed under `hb`-predecessors. -/
def IsDown (D : Finset (TEv C V T)) : Prop :=
  D ⊆ G.E ∧ Maz.PrefixClosed G.base (↑D : Set (TEv C V T))

/-- `G'` is a prefix of `G`. -/
def IsPrefix (G' G : Graph C V T) : Prop := ∃ D, G.IsDown D ∧ G' = G.restrict D

/-! ### Append and the graph of a word (Definition 3.9) -/

open Classical in
/-- The events of the token `τ` in `G`. -/
def evsOf (τ : T) : Finset (TEv C V T) := G.E.filter fun x => x.tok = τ

/-- The number of events of the token `τ` in `G` (text: `n_τ`). -/
def count (τ : T) : ℕ := (G.evsOf τ).card

/-- The event that appending the action `a` to `G` adds. -/
def newEv (a : Action C V T) : TEv C V T :=
  ⟨a.tok, G.count a.tok, a.rd, a.wr⟩

open Classical in
/-- `G ⊕ a`. -/
def app (a : Action C V T) : Graph C V T where
  s0 := G.s0
  E := insert (G.newEv a) G.E
  rf := fun x c =>
    if x = G.newEv a then (if c ∈ dom a.rd then some (G.last c) else none) else G.rf x c
  co := fun c => if c ∈ dom a.wr then G.co c ++ [G.newEv a] else G.co c

open Classical in
/-- Linear extensions of `hb` on the token events (Definition 3.8, `Lin(G)`). -/
def IsLin (L : List (TEv C V T)) : Prop :=
  L.Nodup ∧ (∀ e, e ∈ L ↔ e ∈ G.E) ∧ ∀ e e', G.base e e' → L.Before e e'

end Graph

/-- The initial graph for the state `s` (Definition 3.2). -/
def Graph.initial (s : State C V) : Graph C V T where
  s0 := s
  E := ∅
  rf := fun _ _ => none
  co := fun _ => []

/-- The graph of a word of actions from a state (Definition 3.9). -/
def gr (s : State C V) (σ : List (Action C V T)) : Graph C V T :=
  σ.foldl Graph.app (Graph.initial s)

/-- The semantics of a token system: its complete consistent graphs with an
initial state of the system (Definition 3.5). -/
def System.sem (M : System C V T) : Set (Graph C V T) :=
  {G | G.Complete M ∧ G.s0 ∈ M.init}

end Tla
