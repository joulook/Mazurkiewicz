import Mazurkiewicz.Induction.Decide.Reach
import Mazurkiewicz.Induction.ErrEnc
import Mazurkiewicz.Induction.AssertExample

/-!
# Decidable assertion safety through the error encoding

`induction-popl`, `dpor.tex`, lem:errenc (1): "`Q̂'` is a plain program; it is
bounded by `n` iff `Q'` is, and effectively given if `Q'` is." Where each part
is in Lean:

* "plain program": by the type, `SProgram.enc m Q : Program` (`ErrGraph.lean`).
* "bounded by `n` iff": `SProgram.enc_bounded` (`ErrEnc.lean`).
* "effectively given": there is no Lean proposition for it. It is rendered by
  `SProgram.enc` being a computable `def` with the defining equation
  `SProgram.enc_step` (here), and by a decision procedure that uses it:
  `safeErrB`, with `safeErrB_iff`: for `Q` bounded by `n` and without marker
  actions, `safeErrB m Q n` decides assertion safety `Q.SafeE BadErr` under SC
  (the numeric bound is needed by this decision procedure, not by the
  encoding)
  (prop:bounded-decidable applied to `Q̂`, with the remark after cor:errenc,
  `safeE_badErr_iff`).

What is restricted with respect to the paper.

* Markers: def:errenc takes pairwise different locations `λ_t` for `t ∈ Tid`,
  and `Tid` is finite in the paper. In Lean `Tid = ℕ`, so `Markers` supplies
  a marker `m.lam t` for every natural number `t`, and `SProgram.NoMark m`
  (the paper's condition "no action of `Q'` reads or writes some `λ_t`")
  excludes that whole infinite range on all traces, also for identifiers
  that are not threads of `Q`. `Markers` also carries the inverse `m.own`,
  which decides whether a location is a marker; the paper uses this
  decidability without naming it (proof of cor:errenc).
* Not a restriction: errors are last in their thread (the field
  `SProgram.stop`), as def:program (i) of the paper requires.
* The input `Q` is a simple program (read, write and error labels); only its
  encoding is plain. SC only, `Val = Loc = ℕ` (as `safeB`).
* `SProgram.Bounded n` bounds the traces of every thread identifier in `ℕ`,
  not only of the threads of `Q` (as `Program.Bounded`, see
  `Decide/Reach.lean`).
* `safeErrB` is an executable procedure relative to executable
  implementations of all supplied functions and decision instances (here:
  `Q.step`, `Q.mem`, and the marker data `m.lam`, `m.own`, `m.ve`). The
  theorem `safeErrB_iff` proves its exact logical specification; it does not
  formalize computability of arbitrary inputs or a machine encoding.
-/

namespace Trust

/-- lem:errenc (1), "effectively given": the step function of the encoding is
the step function of `Q` followed by the encoding of the action, by
definition. -/
theorem SProgram.enc_step (m : Markers) (Q : SProgram) (t : Tid) (u : List (Option Val)) :
    (Q.enc m).step t u = (Q.step t u).map (SAct.enc m t) := rfl

/-- Assertion safety, decided on the error encoding: no graph of
`reachAll (Q.enc m) n` has an event on a marker. An executable procedure
relative to executable implementations of all supplied functions and decision
instances. The theorem (`safeErrB_iff`) proves its exact logical
specification; it does not formalize computability of arbitrary inputs or a
machine encoding. -/
def safeErrB (m : Markers) (Q : SProgram) (n : ℕ) : Bool :=
  safeB (Q.enc m) n (fun H => decide (∃ e ∈ H.events, m.isMark e = true))

/-- For `Q` bounded by `n` and without marker actions, `safeErrB` decides
assertion safety under SC. -/
theorem safeErrB_iff (m : Markers) {Q : SProgram} (hQ : Q.NoMark m) {n : ℕ}
    (hn : Q.Bounded n) : safeErrB m Q n = true ↔ Q.SafeE BadErr := by
  rw [safeE_badErr_iff m hQ]
  unfold safeErrB
  rw [safeB_iff ((SProgram.enc_bounded m Q n).mpr hn)]
  have hset : {H : Graph | decide (∃ e ∈ H.events, m.isMark e = true) = true} = BadMark m :=
    Set.ext fun _ => decide_eq_true_iff
  rw [hset]

/-! ### Runs -/

namespace Examples

set_option linter.hashCommand false

-- the assertion example `rwa`, `n = 2`: no reachable graph of its encoding of
-- size at most `1 + 2·2` has an event on a marker (`rwa` is not bounded, so
-- this run checks that slice only)
#guard safeErrB Assert.mk Assert.rwa 2

/-- One thread: it reads the location `0` and fails if the read returned `0`. -/
def errP : SProgram where
  threads := [0]
  threads_nodup := by decide
  step := fun t u =>
    if t = 0 then
      if u = [] then some (.read 0) else if u = [some 0] then some .err else none
    else none
  mem := fun _ => 0
  step_none := by
    intro t ht
    have : t ≠ 0 := by simpa using ht
    simp [this]
  stop := by
    intro t u _
    have h1 : u ++ [none] ≠ [] := by simp
    have h2 : u ++ [none] ≠ [some 0] := by
      intro h
      have := congrArg List.getLast? h
      simp at this
    simp [h1, h2]

-- `errP`, `n = 2`: some reachable graph of its encoding of size at most
-- `1 + 2·1` has an event on a marker
#guard !safeErrB Assert.mk errP 2

end Examples

end Trust
