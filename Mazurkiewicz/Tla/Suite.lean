import Mazurkiewicz.Tla.Enum
import Mathlib.Data.Fin.VecNotation

/-!
# Systems given by rules, and the models of the suite

A *rule* gives a token by the list of the cells it reads and a function of
the values read. `ofRules` makes a token system from rules; footprint
soundness holds by construction, because the function is applied to the
state with every other cell set to a default value. For each token, the
domain of every read map is then the fixed list of cells of its rule; the
values recorded vary with the state.

For cells `Fin k`, natural values and tokens `Fin m`, the enumeration of
`Tla/Enum.lean` is evaluated by the kernel on models of the suite of
`tla-popl`, Appendix A. For each model, `…_sem` states the number of graphs of
its semantics (`SemCard`); for ten of them, `…_valid` states the number of
consistent graphs (`ValidCard`). The bound on the length of the runs is
established by the same evaluation (`fbounded`). The order of the tokens is the order of their
indices.

Models: `S₁`, `S₁b`, `S₂`, `S₃`, `S₄`, `S₄b`, `S₅`, `S₆`, `S₇`, `S₈ʷ(3)`,
`S₈ʳ(2)`, `S₉`, `S₁₀`, `S₁₁`, `S₁₂`, `S₁₃`, `S₁₄`, `S₁₅`, `S₁₆`, the system of
Example 7.13, and two-phase commit with three resource managers. Not here:
`S₁₇` and `S₁₈`, in which the cells that a token reads depend on the state (a
rule has one list of read cells), the flagged variants `S₂f`, `S₃f`, and the families `S₈` for a
general number of tokens.
-/

namespace Tla

variable {C V T : Type*}

/-! ### Rules -/

/-- A token given by the cells it reads and a function of their values: no
footprint if the token is not defined, otherwise the cells written with their
values. For a cell listed twice, the first value counts. -/
structure Rule (C V : Type*) where
  /-- the cells read -/
  reads : List C
  /-- the writes, as a function of the values of the cells read -/
  body : (C → V) → Option (List (C × V))

/-- A rule with a guard. -/
def Rule.guarded (reads : List C) (g : (C → V) → Bool) (ws : (C → V) → List (C × V)) :
    Rule C V :=
  ⟨reads, fun s => if g s then some (ws s) else none⟩

section OfRules

variable [DecidableEq C]

/-- The state with every cell outside `l` set to `d`. -/
def mask (d : V) (l : List C) (s : State C V) : State C V := fun c => if c ∈ l then s c else d

/-- The read map of a rule at a state. -/
def readMap (l : List C) (s : State C V) : PMap C V := fun c => if c ∈ l then some (s c) else none

/-- The write map of a list of writes. -/
def writeMap (ws : List (C × V)) : PMap C V := fun c =>
  (ws.find? fun p => p.1 = c).map Prod.snd

theorem readMap_agrees (l : List C) (s : State C V) : Agrees (readMap l s) s := by
  intro c v hv
  unfold readMap at hv
  by_cases hc : c ∈ l
  · rw [ite_eq_left hc] at hv
    exact Option.some.inj hv
  · rw [ite_eq_right hc] at hv
    cases hv

theorem mask_eq_of_agrees {d : V} {l : List C} {s s' : State C V}
    (h : Agrees (readMap l s) s') : mask d l s' = mask d l s := by
  funext c
  unfold mask
  by_cases hc : c ∈ l
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact h c (s c) (by unfold readMap; rw [ite_eq_left hc])
  · rw [ite_eq_right hc, ite_eq_right hc]

theorem readMap_eq_of_agrees {l : List C} {s s' : State C V}
    (h : Agrees (readMap l s) s') : readMap l s' = readMap l s := by
  funext c
  unfold readMap
  by_cases hc : c ∈ l
  · rw [ite_eq_left hc, ite_eq_left hc]
    exact congrArg some (h c (s c) (by unfold readMap; rw [ite_eq_left hc]))
  · rw [ite_eq_right hc, ite_eq_right hc]

/-- The token system of a family of rules, with one initial state. -/
def ofRules (d : V) (rules : T → Rule C V) (s₀ : State C V) : System C V T where
  init := {s₀}
  ev := fun τ s =>
    ((rules τ).body (mask d (rules τ).reads s)).map fun ws =>
      ⟨readMap (rules τ).reads s, writeMap ws⟩
  fs1 := by
    intro τ s f h
    obtain ⟨ws, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact readMap_agrees _ s
  fs2 := by
    intro τ s s' f h hag
    obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.mp h
    have hag' : Agrees (readMap (rules τ).reads s) s' := hag
    rw [mask_eq_of_agrees hag', hws, readMap_eq_of_agrees hag']
    rfl

end OfRules

/-! ### Rules over `Fin k`, natural values and tokens `Fin m` -/

section FinRules

variable {k m : ℕ}

/-- The token system of rules over the cells `Fin k`, with default value `0`. -/
abbrev fsys (rules : Fin m → Rule (Fin k) ℕ) (s₀ : State (Fin k) ℕ) :
    System (Fin k) ℕ (Fin m) :=
  ofRules 0 rules s₀

/-- The test of boundedness for `fsys`. -/
abbrev fbounded (rules : Fin m → Rule (Fin k) ℕ) (s₀ : State (Fin k) ℕ) (n : ℕ) : Bool :=
  boundedC (fsys rules s₀) (List.finRange k) (List.finRange m) n s₀

/-- The number of maximal runs of the exploration of `fsys`. -/
abbrev fenum (rules : Fin m → Rule (Fin k) ℕ) (s₀ : State (Fin k) ℕ) (n : ℕ) : ℕ :=
  (enumC (fsys rules s₀) (List.finRange k) (List.finRange m) n s₀).length

/-- The number of runs of the exploration of `fsys`. -/
abbrev fnodes (rules : Fin m → Rule (Fin k) ℕ) (s₀ : State (Fin k) ℕ) (n : ℕ) : ℕ :=
  (nodes (fsys rules s₀) (List.finRange k) (List.finRange m) n s₀ [] []).length

/-- `M` has exactly `j` graphs in its semantics. -/
def SemCard (M : System C V T) (j : ℕ) : Prop :=
  ∃ out : List (Graph C V T), out.Nodup ∧ out.length = j ∧ ∀ G, G ∈ out ↔ G ∈ M.sem

/-- `M` has exactly `j` consistent graphs with the initial state `s₀`. -/
def ValidCard (M : System C V T) (s₀ : State C V) (j : ℕ) : Prop :=
  ∃ out : List (Graph C V T), out.Nodup ∧ out.length = j ∧
    ∀ G, G ∈ out ↔ G.Valid M ∧ G.s0 = s₀

theorem fsys_semCard (rules : Fin m → Rule (Fin k) ℕ) (s₀ : State (Fin k) ℕ) {n j : ℕ}
    (hB : fbounded rules s₀ n = true) (hj : fenum rules s₀ n = j) :
    SemCard (fsys rules s₀) j :=
  sem_card (fun c => List.mem_finRange c) (fun τ => List.mem_finRange τ)
    (List.nodup_finRange m) rfl hB hj

theorem fsys_validCard (rules : Fin m → Rule (Fin k) ℕ) (s₀ : State (Fin k) ℕ) {n j : ℕ}
    (hB : fbounded rules s₀ n = true) (hj : fnodes rules s₀ n = j) :
    ValidCard (fsys rules s₀) s₀ j :=
  valid_card (fun c => List.mem_finRange c) (fun τ => List.mem_finRange τ)
    (List.nodup_finRange m) rfl hB hj

end FinRules

/-! ### The models -/

/-- The state in which every cell is `0`. -/
def zero (k : ℕ) : State (Fin k) ℕ := fun _ => 0

/-- `S₁`: `P: x = 0 ∧ x' = 1`, `Q: x = 0 ∧ x' = 2`. Cell `x = 0`. -/
def S1r : Fin 2 → Rule (Fin 1) ℕ :=
  ![.guarded [0] (fun s => s 0 = 0) (fun _ => [(0, 1)]),
    .guarded [0] (fun s => s 0 = 0) (fun _ => [(0, 2)])]

theorem S1r_sem : SemCard (fsys S1r (zero 1)) 2 :=
  fsys_semCard S1r (zero 1) (n := 1) (by decide) (by decide)

theorem S1r_valid : ValidCard (fsys S1r (zero 1)) (zero 1) 3 :=
  fsys_validCard S1r (zero 1) (n := 1) (by decide) (by decide)

/-- `S₄`: `P: p = 0 ∧ p' = 1 ∧ x' = 1`, `Q: q = 0 ∧ q' = 1 ∧ x' = 2`.
Cells `p = 0`, `q = 1`, `x = 2`. -/
def S4r : Fin 2 → Rule (Fin 3) ℕ :=
  ![.guarded [0] (fun s => s 0 = 0) (fun _ => [(0, 1), (2, 1)]),
    .guarded [1] (fun s => s 1 = 0) (fun _ => [(1, 1), (2, 2)])]

theorem S4r_sem : SemCard (fsys S4r (zero 3)) 2 :=
  fsys_semCard S4r (zero 3) (n := 2) (by decide) (by decide)

theorem S4r_valid : ValidCard (fsys S4r (zero 3)) (zero 3) 5 :=
  fsys_validCard S4r (zero 3) (n := 2) (by decide) (by decide)

/-- `S₅`: `P: p = 0 ∧ p' = 1 ∧ x' = x + 1`, `Q: q = 0 ∧ q' = 1 ∧ y' = x`.
Cells `p = 0`, `q = 1`, `x = 2`, `y = 3`. -/
def S5r : Fin 2 → Rule (Fin 4) ℕ :=
  ![.guarded [0, 2] (fun s => s 0 = 0) (fun s => [(0, 1), (2, s 2 + 1)]),
    .guarded [1, 2] (fun s => s 1 = 0) (fun s => [(1, 1), (3, s 2)])]

theorem S5r_sem : SemCard (fsys S5r (zero 4)) 2 :=
  fsys_semCard S5r (zero 4) (n := 2) (by decide) (by decide)

theorem S5r_valid : ValidCard (fsys S5r (zero 4)) (zero 4) 5 :=
  fsys_validCard S5r (zero 4) (n := 2) (by decide) (by decide)

/-- `S₆`: `P: y = 0 ∧ x = 0 ∧ y' = 1`, `Q: z = 0 ∧ x = 0 ∧ z' = 1`.
Cells `x = 0`, `y = 1`, `z = 2`. -/
def S6r : Fin 2 → Rule (Fin 3) ℕ :=
  ![.guarded [1, 0] (fun s => s 1 = 0 && s 0 = 0) (fun _ => [(1, 1)]),
    .guarded [2, 0] (fun s => s 2 = 0 && s 0 = 0) (fun _ => [(2, 1)])]

theorem S6r_sem : SemCard (fsys S6r (zero 3)) 1 :=
  fsys_semCard S6r (zero 3) (n := 2) (by decide) (by decide)

theorem S6r_valid : ValidCard (fsys S6r (zero 3)) (zero 3) 4 :=
  fsys_validCard S6r (zero 3) (n := 2) (by decide) (by decide)

/-- `S₈ʷ(3)`: `Wᵢ: xᵢ = 0 ∧ xᵢ' = 1` for three cells. -/
def S8w3r : Fin 3 → Rule (Fin 3) ℕ := fun i =>
  .guarded [i] (fun s => s i = 0) (fun _ => [(i, 1)])

theorem S8w3r_sem : SemCard (fsys S8w3r (zero 3)) 1 :=
  fsys_semCard S8w3r (zero 3) (n := 3) (by decide) (by decide)

/-- One complete graph and `2 ^ 3` consistent graphs (Remark 7.7). -/
theorem S8w3r_valid : ValidCard (fsys S8w3r (zero 3)) (zero 3) 8 :=
  fsys_validCard S8w3r (zero 3) (n := 3) (by decide) (by decide)

/-- `S₉`: `P: x = 1 ∧ y' = 1`, `Q: x' = 1`. Cells `x = 0`, `y = 1`. -/
def S9r : Fin 2 → Rule (Fin 2) ℕ :=
  ![.guarded [0] (fun s => s 0 = 1) (fun _ => [(1, 1)]),
    .guarded [] (fun _ => true) (fun _ => [(0, 1)])]

theorem S9r_sem : SemCard (fsys S9r (zero 2)) 1 :=
  fsys_semCard S9r (zero 2) (n := 2) (by decide) (by decide)

theorem S9r_valid : ValidCard (fsys S9r (zero 2)) (zero 2) 3 :=
  fsys_validCard S9r (zero 2) (n := 2) (by decide) (by decide)

/-- `S₁₃`, mutual exclusion with a lock:
`Eᵢ: pcᵢ = 0 ∧ l = 0 ∧ l' = 1 ∧ pcᵢ' = 1`, `Xᵢ: pcᵢ = 1 ∧ l' = 0 ∧ pcᵢ' = 2`.
Cells `pc₁ = 0`, `pc₂ = 1`, `l = 2`; tokens `E₁, X₁, E₂, X₂`. -/
def S13r : Fin 4 → Rule (Fin 3) ℕ :=
  ![.guarded [0, 2] (fun s => s 0 = 0 && s 2 = 0) (fun _ => [(2, 1), (0, 1)]),
    .guarded [0] (fun s => s 0 = 1) (fun _ => [(2, 0), (0, 2)]),
    .guarded [1, 2] (fun s => s 1 = 0 && s 2 = 0) (fun _ => [(2, 1), (1, 1)]),
    .guarded [1] (fun s => s 1 = 1) (fun _ => [(2, 0), (1, 2)])]

theorem S13r_sem : SemCard (fsys S13r (zero 3)) 2 :=
  fsys_semCard S13r (zero 3) (n := 4) (by decide) (by decide)

theorem S13r_valid : ValidCard (fsys S13r (zero 3)) (zero 3) 9 :=
  fsys_validCard S13r (zero 3) (n := 4) (by decide) (by decide)

/-- The system of Example 7.13: `A: x = 0 ∧ y = 0 ∧ x' = 1 ∧ y' = 1`,
`B: x = 0 ∧ x' = 2`, `C: y = 0 ∧ y' = 2`. Cells `x = 0`, `y = 1`. -/
def forkr : Fin 3 → Rule (Fin 2) ℕ :=
  ![.guarded [0, 1] (fun s => s 0 = 0 && s 1 = 0) (fun _ => [(0, 1), (1, 1)]),
    .guarded [0] (fun s => s 0 = 0) (fun _ => [(0, 2)]),
    .guarded [1] (fun s => s 1 = 0) (fun _ => [(1, 2)])]

theorem forkr_sem : SemCard (fsys forkr (zero 2)) 2 :=
  fsys_semCard forkr (zero 2) (n := 2) (by decide) (by decide)

theorem forkr_valid : ValidCard (fsys forkr (zero 2)) (zero 2) 5 :=
  fsys_validCard forkr (zero 2) (n := 2) (by decide) (by decide)

/-! Further models of the suite. In `S₂` and `S₃` the token `P` occurs twice
in some runs. -/

/-- `S₂`: `P: y' = if x = 0 then 1 else 2`, `Q: x' = 1`, `R: y = 1 ∧ z' = 1`.
Cells `x = 0`, `y = 1`, `z = 2`. -/
def S2r : Fin 3 → Rule (Fin 3) ℕ :=
  ![.guarded [0] (fun _ => true) (fun s => [(1, if s 0 = 0 then 1 else 2)]),
    .guarded [] (fun _ => true) (fun _ => [(0, 1)]),
    .guarded [1] (fun s => s 1 = 1) (fun _ => [(2, 1)])]

theorem S2r_sem : SemCard (fsys S2r (zero 3)) 3 :=
  fsys_semCard S2r (zero 3) (n := 4) (by decide) (by decide)

/-- `S₃`: `P: z' = x + y`, `Q: x' = 1`, `R: y' = 1`. Cells `x = 0`, `y = 1`,
`z = 2`. -/
def S3r : Fin 3 → Rule (Fin 3) ℕ :=
  ![.guarded [0, 1] (fun _ => true) (fun s => [(2, s 0 + s 1)]),
    .guarded [] (fun _ => true) (fun _ => [(0, 1)]),
    .guarded [] (fun _ => true) (fun _ => [(1, 1)])]

theorem S3r_sem : SemCard (fsys S3r (zero 3)) 3 :=
  fsys_semCard S3r (zero 3) (n := 4) (by decide) (by decide)

/-- `S₄b`: `S₄` with `x' = 1` in both tokens. -/
def S4br : Fin 2 → Rule (Fin 3) ℕ :=
  ![.guarded [0] (fun s => s 0 = 0) (fun _ => [(0, 1), (2, 1)]),
    .guarded [1] (fun s => s 1 = 0) (fun _ => [(1, 1), (2, 1)])]

theorem S4br_sem : SemCard (fsys S4br (zero 3)) 2 :=
  fsys_semCard S4br (zero 3) (n := 2) (by decide) (by decide)

/-- `S₇`: `P: p = 0 ∧ p' = 1 ∧ a' = x ∧ x' = 1`,
`Q: q = 0 ∧ q' = 1 ∧ b' = x ∧ x' = 2`. Cells `p = 0`, `q = 1`, `a = 2`,
`b = 3`, `x = 4`. -/
def S7r : Fin 2 → Rule (Fin 5) ℕ :=
  ![.guarded [0, 4] (fun s => s 0 = 0) (fun s => [(0, 1), (2, s 4), (4, 1)]),
    .guarded [1, 4] (fun s => s 1 = 0) (fun s => [(1, 1), (3, s 4), (4, 2)])]

theorem S7r_sem : SemCard (fsys S7r (zero 5)) 2 :=
  fsys_semCard S7r (zero 5) (n := 2) (by decide) (by decide)

/-- `S₈ʳ(2)`: `Rᵢ: rᵢ = 0 ∧ rᵢ' = 1 + x` for `i = 1, 2`, and `W: x' = 1`.
Cells `r₁ = 0`, `r₂ = 1`, `x = 2`. -/
def S8r2r : Fin 3 → Rule (Fin 3) ℕ :=
  ![.guarded [0, 2] (fun s => s 0 = 0) (fun s => [(0, 1 + s 2)]),
    .guarded [1, 2] (fun s => s 1 = 0) (fun s => [(1, 1 + s 2)]),
    .guarded [] (fun _ => true) (fun _ => [(2, 1)])]

theorem S8r2r_sem : SemCard (fsys S8r2r (zero 3)) 4 :=
  fsys_semCard S8r2r (zero 3) (n := 3) (by decide) (by decide)

/-- `S₁₀`: `P: x' = 1`, `Q: y' = 1`. -/
def S10r : Fin 2 → Rule (Fin 2) ℕ :=
  ![.guarded [] (fun _ => true) (fun _ => [(0, 1)]),
    .guarded [] (fun _ => true) (fun _ => [(1, 1)])]

theorem S10r_sem : SemCard (fsys S10r (zero 2)) 1 :=
  fsys_semCard S10r (zero 2) (n := 2) (by decide) (by decide)

/-- `S₁₁`: `P: x = 1 ∧ x' = 1`, with `x = 1` initially. Its only graph has no
event: the evaluation of `P` is defined, and `P` is refused. -/
def S11r : Fin 1 → Rule (Fin 1) ℕ :=
  ![.guarded [0] (fun s => s 0 = 1) (fun _ => [(0, 1)])]

theorem S11r_sem : SemCard (fsys S11r (fun _ => 1)) 1 :=
  fsys_semCard S11r (fun _ => 1) (n := 0) (by decide) (by decide)

/-- `S₁₂`: `Q: x' = 1 ∧ y' = 1`, `P: x = 1 ∧ y = 0 ∧ z' = 1`. Cells `x = 0`,
`y = 1`, `z = 2`. -/
def S12r : Fin 2 → Rule (Fin 3) ℕ :=
  ![.guarded [] (fun _ => true) (fun _ => [(0, 1), (1, 1)]),
    .guarded [0, 1] (fun s => s 0 = 1 && s 1 = 0) (fun _ => [(2, 1)])]

theorem S12r_sem : SemCard (fsys S12r (zero 3)) 1 :=
  fsys_semCard S12r (zero 3) (n := 1) (by decide) (by decide)

/-- `S₁₅`: `P: y = 0 ∧ x' = 1`, `Q: x = 0 ∧ y' = 1`. Cells `x = 0`, `y = 1`. -/
def S15r : Fin 2 → Rule (Fin 2) ℕ :=
  ![.guarded [1] (fun s => s 1 = 0) (fun _ => [(0, 1)]),
    .guarded [0] (fun s => s 0 = 0) (fun _ => [(1, 1)])]

theorem S15r_sem : SemCard (fsys S15r (zero 2)) 2 :=
  fsys_semCard S15r (zero 2) (n := 1) (by decide) (by decide)

/-- `S₁₆`: `T₁, T₂: x = 1 ∧ x' = 2`, `T₃: x = 0 ∧ x' = 1`. -/
def S16r : Fin 3 → Rule (Fin 1) ℕ :=
  ![.guarded [0] (fun s => s 0 = 1) (fun _ => [(0, 2)]),
    .guarded [0] (fun s => s 0 = 1) (fun _ => [(0, 2)]),
    .guarded [0] (fun s => s 0 = 0) (fun _ => [(0, 1)])]

theorem S16r_sem : SemCard (fsys S16r (zero 1)) 2 :=
  fsys_semCard S16r (zero 1) (n := 2) (by decide) (by decide)

/-- `S₁b`: `S₁` with `x' = 1` in both tokens. -/
def S1br : Fin 2 → Rule (Fin 1) ℕ :=
  ![.guarded [0] (fun s => s 0 = 0) (fun _ => [(0, 1)]),
    .guarded [0] (fun s => s 0 = 0) (fun _ => [(0, 1)])]

theorem S1br_sem : SemCard (fsys S1br (zero 1)) 2 :=
  fsys_semCard S1br (zero 1) (n := 1) (by decide) (by decide)

/-- `S₁₄`, two-phase commit with two resource managers (Appendix A).
Cells: `rm₁ = 0`, `rm₂ = 1` (working `0`, prepared `1`, committed `2`,
aborted `3`), `tm = 2` (init `0`, committed `1`, aborted `2`), `tp₁ = 3`,
`tp₂ = 4`, `m_prep,1 = 5`, `m_prep,2 = 6`, `m_commit = 7`, `m_abort = 8`.
Tokens, in this order: `Prepare₁`, `Prepare₂`, `RcvPrepared₁`,
`RcvPrepared₂`, `Commit`, `Abort`, `ChooseAbort₁`, `ChooseAbort₂`,
`RcvCommit₁`, `RcvCommit₂`, `RcvAbort₁`, `RcvAbort₂`. -/
def S14r : Fin 12 → Rule (Fin 9) ℕ :=
  ![.guarded [0] (fun s => s 0 = 0) (fun _ => [(0, 1), (5, 1)]),
    .guarded [1] (fun s => s 1 = 0) (fun _ => [(1, 1), (6, 1)]),
    .guarded [2, 5] (fun s => s 2 = 0 && s 5 = 1) (fun _ => [(3, 1)]),
    .guarded [2, 6] (fun s => s 2 = 0 && s 6 = 1) (fun _ => [(4, 1)]),
    .guarded [2, 3, 4] (fun s => s 2 = 0 && s 3 = 1 && s 4 = 1) (fun _ => [(2, 1), (7, 1)]),
    .guarded [2] (fun s => s 2 = 0) (fun _ => [(2, 2), (8, 1)]),
    .guarded [0] (fun s => s 0 = 0) (fun _ => [(0, 3)]),
    .guarded [1] (fun s => s 1 = 0) (fun _ => [(1, 3)]),
    .guarded [7] (fun s => s 7 = 1) (fun _ => [(0, 2)]),
    .guarded [7] (fun s => s 7 = 1) (fun _ => [(1, 2)]),
    .guarded [8] (fun s => s 8 = 1) (fun _ => [(0, 3)]),
    .guarded [8] (fun s => s 8 = 1) (fun _ => [(1, 3)])]

/-- `S₁₄` has 17 graphs in its semantics. -/
theorem S14r_sem : SemCard (fsys S14r (zero 9)) 17 :=
  fsys_semCard S14r (zero 9) (n := 7) (by decide) (by decide)

/-- `S₁₄` has 69 consistent graphs (Remark 7.7). -/
theorem S14r_valid : ValidCard (fsys S14r (zero 9)) (zero 9) 69 :=
  fsys_validCard S14r (zero 9) (n := 7) (by decide) (by decide)

/-- Two-phase commit with three resource managers. Cells: `rmᵣ = r - 1`,
`tm = 3`, `tpᵣ = 3 + r`, `m_prep,r = 6 + r`, `m_commit = 10`, `m_abort = 11`,
with the values of `S₁₄`. Tokens, in this order: `Prepareᵣ`, `RcvPreparedᵣ`
(`r = 1, 2, 3`), `Commit`, `Abort`, `ChooseAbortᵣ`, `RcvCommitᵣ`,
`RcvAbortᵣ`. -/
def TP3r : Fin 17 → Rule (Fin 12) ℕ :=
  ![.guarded [0] (fun s => s 0 = 0) (fun _ => [(0, 1), (7, 1)]),
    .guarded [1] (fun s => s 1 = 0) (fun _ => [(1, 1), (8, 1)]),
    .guarded [2] (fun s => s 2 = 0) (fun _ => [(2, 1), (9, 1)]),
    .guarded [3, 7] (fun s => s 3 = 0 && s 7 = 1) (fun _ => [(4, 1)]),
    .guarded [3, 8] (fun s => s 3 = 0 && s 8 = 1) (fun _ => [(5, 1)]),
    .guarded [3, 9] (fun s => s 3 = 0 && s 9 = 1) (fun _ => [(6, 1)]),
    .guarded [3, 4, 5, 6] (fun s => s 3 = 0 && s 4 = 1 && s 5 = 1 && s 6 = 1)
      (fun _ => [(3, 1), (10, 1)]),
    .guarded [3] (fun s => s 3 = 0) (fun _ => [(3, 2), (11, 1)]),
    .guarded [0] (fun s => s 0 = 0) (fun _ => [(0, 3)]),
    .guarded [1] (fun s => s 1 = 0) (fun _ => [(1, 3)]),
    .guarded [2] (fun s => s 2 = 0) (fun _ => [(2, 3)]),
    .guarded [10] (fun s => s 10 = 1) (fun _ => [(0, 2)]),
    .guarded [10] (fun s => s 10 = 1) (fun _ => [(1, 2)]),
    .guarded [10] (fun s => s 10 = 1) (fun _ => [(2, 2)]),
    .guarded [11] (fun s => s 11 = 1) (fun _ => [(0, 3)]),
    .guarded [11] (fun s => s 11 = 1) (fun _ => [(1, 3)]),
    .guarded [11] (fun s => s 11 = 1) (fun _ => [(2, 3)])]

/-- Two-phase commit with three resource managers has 65 graphs in its
semantics. (`decide +kernel`: the test is evaluated by the kernel only; the
elaborator's own evaluation exceeds its recursion limit on this model.) -/
theorem TP3r_sem : SemCard (fsys TP3r (zero 12)) 65 :=
  fsys_semCard TP3r (zero 12) (n := 10) (by decide +kernel) (by decide +kernel)

/-- It has 415 consistent graphs (Remark 7.7). -/
theorem TP3r_valid : ValidCard (fsys TP3r (zero 12)) (zero 12) 415 :=
  fsys_validCard TP3r (zero 12) (n := 10) (by decide +kernel) (by decide +kernel)

end Tla
