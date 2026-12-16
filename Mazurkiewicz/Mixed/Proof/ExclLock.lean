import Mazurkiewicz.Mixed.Proof.ExclDefs

/-!
# Mixed with exclusive accesses: programs from tables, and locks

* `mkProgX`: a mixed program from a table of next labels (`Condpor.mkProg`), cut at `n` actions
  per thread, after a `block`, an `error` or a blocking receive that returned `⊥` (Must's
  `Lab.Stops`), and at an ND label with an empty set.
* `exFlagX`, `mkXProgX`: a program with exclusive accesses from a table of flags
  (`Condpor.exFlag`, `Condpor.mkXProg`): a flagged read is exclusive; a flagged write is exclusive
  if it comes directly after a flagged read of the same location that returned a value.
* `XOp`, `XState`, `lockSysX`: `Condpor.LOp`, `LState`, `lockSys` over mixed labels. A lock is a
  location with `0` (free) and `1` (held); each thread has a hold count per lock, a function of
  its trace.
  - `lock l`, count `0`: an exclusive read of `l`; on `0` an exclusive write of `1`; otherwise a
    `block` event, after which the thread stops. Count `> 0`: a local step.
  - `tryLock l k`, count `0`: as `lock` (the exclusive read is emitted), but on failure no
    additional failure event, and the next `k` calls are skipped. Count `> 0`: a local step.
  - `unlock l`: count `0`, `error`; count `1`, a write of `0`; count `> 1`, a local step.
  - `faa x` (an exclusive read; an exclusive write of the value read plus one) and `cas x a b`
    (an exclusive read; on `a` an exclusive write of `b`, otherwise nothing) are added to
    `Condpor.LOp`; `msg m` emits the message label `m`; `rd`, `wr` are plain accesses.
  - Condpor's local step `gen 0` is the ND event `nd {0}` (one outcome); Condpor's constraint
    evaluation `ev` has no counterpart (mixed graphs have no constraint events).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-! ### Programs from tables -/

/-- The label stops its thread when it returns `⊥` (a Boolean `Must.Lab.Stops`). -/
def stopB : Option (Lab Q) → Bool
  | some (.msg .block) => true
  | some (.msg .error) => true
  | some (.msg (.recv a _)) => a.blocking
  | _ => false

theorem stopB_of_stops {l : Must.Lab Q} (h : l.Stops) : stopB (some (Lab.msg l)) = true := by
  cases l <;> simp_all [Must.Lab.Stops, stopB]

/-- Some earlier label of the thread stops it and returned `⊥`. -/
def stoppedX (f : Tid → List (Option Val) → Option (Lab Q)) (t : Tid) (u : List (Option Val)) :
    Bool :=
  (List.range u.length).any (fun i => stopB (f t (u.take i)) && (u[i]? == some none))

/-- An ND label with an empty set. -/
def emptyND : Option (Lab Q) → Bool
  | some (.msg (.nd S)) => decide (S = ∅)
  | _ => false

/-- The mixed program with the table `f` of next labels (`Condpor.mkProg`). -/
def mkProgX (threads : List Tid) (hnd : threads.Nodup)
    (f : Tid → List (Option Val) → Option (Lab Q)) (init : Loc → Val) (n : ℕ) : Program Q where
  threads := threads
  nodup := hnd
  step := fun t u =>
    if n ≤ u.length ∨ t ∉ threads ∨ stoppedX f t u = true ∨ emptyND (f t u) = true then none
    else f t u
  init := init
  step_none := by
    intro t ht
    simp [ht]
  stop := by
    intro t u l h hs
    by_cases hc : n ≤ u.length ∨ t ∉ threads ∨ stoppedX f t u = true ∨ emptyND (f t u) = true
    · simp [hc] at h
    · simp only [hc, ↓reduceIte] at h
      have hst : stoppedX f t (u ++ [none]) = true := by
        unfold stoppedX
        rw [List.any_eq_true]
        refine ⟨u.length, by simp, ?_⟩
        simp [h, stopB_of_stops hs]
      simp [hst]
  nd_ne := by
    intro t u S h
    by_cases hc : n ≤ u.length ∨ t ∉ threads ∨ stoppedX f t u = true ∨ emptyND (f t u) = true
    · simp [hc] at h
    · simp only [hc, ↓reduceIte] at h
      have hne : emptyND (f t u) = false := by
        cases hx : emptyND (f t u)
        · rfl
        · exact absurd (Or.inr (Or.inr (Or.inr hx))) hc
      rw [h] at hne
      simp only [emptyND, decide_eq_false_iff_not] at hne
      exact Finset.nonempty_iff_ne_empty.mpr hne

theorem mkProgX_bounded (threads : List Tid) (hnd : threads.Nodup)
    (f : Tid → List (Option Val) → Option (Lab Q)) (init : Loc → Val) (n : ℕ) :
    (mkProgX threads hnd f init n).Bounded n := by
  intro t u hu
  simp [mkProgX, hu]

/-- The flag table read through the labels (`Condpor.exFlag`). -/
def exFlagX (g : Tid → List (Option Val) → Option (Lab Q)) (x : Tid → List (Option Val) → Bool)
    (t : Tid) (u : List (Option Val)) : Bool :=
  match g t u with
  | some (.mem (.read _)) => x t u
  | some (.mem (.write l _)) =>
    x t u && (match u.getLast? with
      | some (some _) => x t u.dropLast && decide (g t u.dropLast = some (.mem (.read l)))
      | _ => false)
  | _ => false

theorem exFlagX_rw {g : Tid → List (Option Val) → Option (Lab Q)}
    {x : Tid → List (Option Val) → Bool} {t : Tid} {u : List (Option Val)}
    (h : exFlagX g x t u = true) : ∃ a, g t u = some (.mem a) := by
  unfold exFlagX at h
  cases hs : g t u with
  | none => simp [hs] at h
  | some a =>
    cases a with
    | msg l => simp [hs] at h
    | mem a => exact ⟨a, rfl⟩

theorem exFlagX_write {g : Tid → List (Option Val) → Option (Lab Q)}
    {x : Tid → List (Option Val) → Bool} {t : Tid} {u : List (Option Val)} {l : Loc} {v : Val}
    (h : exFlagX g x t u = true) (hs : g t u = some (.mem (.write l v))) :
    ∃ u₀ a, u = u₀ ++ [some a] ∧ exFlagX g x t u₀ = true ∧ g t u₀ = some (.mem (.read l)) := by
  unfold exFlagX at h
  rw [hs] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h2⟩ := h
  cases hl : u.getLast? with
  | none => simp [hl] at h2
  | some o =>
    cases o with
    | none => simp [hl] at h2
    | some a =>
      simp only [hl, Bool.and_eq_true, decide_eq_true_eq] at h2
      refine ⟨u.dropLast, a, (List.dropLast_append_getLast? _ hl).symm, ?_, h2.2⟩
      unfold exFlagX
      rw [h2.2]
      exact h2.1

/-- The program with the table `f` of next labels and the table `x` of flags
(`Condpor.mkXProg`). -/
def mkXProgX (threads : List Tid) (hnd : threads.Nodup)
    (f : Tid → List (Option Val) → Option (Lab Q)) (x : Tid → List (Option Val) → Bool)
    (init : Loc → Val) (n : ℕ) : XProg Q where
  toProgram := mkProgX threads hnd f init n
  ex := exFlagX (mkProgX threads hnd f init n).step x
  ex_rw := fun _ _ h => exFlagX_rw h
  ex_write := fun _ _ _ _ h hs => exFlagX_write h hs

theorem mkXProgX_bounded (threads : List Tid) (hnd : threads.Nodup)
    (f : Tid → List (Option Val) → Option (Lab Q)) (x : Tid → List (Option Val) → Bool)
    (init : Loc → Val) (n : ℕ) : (mkXProgX threads hnd f x init n).Bounded n :=
  mkProgX_bounded _ _ _ _ _

/-! ### Locks and read-modify-write calls -/

/-- A call of a thread (`Condpor.LOp` with `faa`, `cas` and message labels). -/
inductive XOp (Q : Type) where
  /-- acquire, blocking -/
  | lock (l : Loc)
  /-- acquire if free; on failure skip the next `k` calls -/
  | tryLock (l : Loc) (k : ℕ)
  /-- release -/
  | unlock (l : Loc)
  /-- a plain read -/
  | rd (x : Loc)
  /-- a plain write -/
  | wr (x : Loc) (v : Val)
  /-- fetch-and-add one -/
  | faa (x : Loc)
  /-- compare-and-swap `a` by `b` -/
  | cas (x : Loc) (a b : Val)
  /-- a message, ND, block or error label -/
  | msg (m : Must.Lab Q)

/-- What the thread does next, apart from the remaining calls (`Condpor.LPhase`). -/
inductive XPhase where
  /-- the next call -/
  | ready
  /-- the exclusive write of an acquire whose read returned `0` -/
  | acquire (l : Loc)
  /-- the exclusive write of `v` to `x` of a `faa` or a successful `cas` -/
  | exw (x : Loc) (v : Val)
  /-- the read of `lock` returned a held state -/
  | blocking

/-- The state of a thread: remaining calls, hold counts, phase (`Condpor.LState`). -/
structure XState (Q : Type) where
  /-- the remaining calls -/
  ops : List (XOp Q)
  /-- the hold count of each lock -/
  holds : Loc → ℕ
  /-- the phase -/
  phase : XPhase

namespace XState

/-- The local step that replaces Condpor's `gen 0`. -/
def localLab : Lab Q := .msg (.nd {0})

/-- The next label of a thread in a state. -/
def act (s : XState Q) : Option (Lab Q) :=
  match s.phase with
  | .acquire l => some (.mem (.write l 1))
  | .exw x v => some (.mem (.write x v))
  | .blocking => some (.msg .block)
  | .ready =>
    match s.ops with
    | [] => none
    | .lock l :: _ => if s.holds l = 0 then some (.mem (.read l)) else some localLab
    | .tryLock l _ :: _ => if s.holds l = 0 then some (.mem (.read l)) else some localLab
    | .unlock l :: _ =>
      if s.holds l = 0 then some (.msg .error)
      else if s.holds l = 1 then some (.mem (.write l 0)) else some localLab
    | .rd x :: _ => some (.mem (.read x))
    | .wr x v :: _ => some (.mem (.write x v))
    | .faa x :: _ => some (.mem (.read x))
    | .cas x _ _ :: _ => some (.mem (.read x))
    | .msg m :: _ => some (.msg m)

/-- The next label is exclusive: the read of an acquire, `faa` or `cas`, or its write. -/
def isEx (s : XState Q) : Bool :=
  match s.phase with
  | .acquire _ => true
  | .exw _ _ => true
  | .blocking => false
  | .ready =>
    match s.ops with
    | .lock l :: _ => decide (s.holds l = 0)
    | .tryLock l _ :: _ => decide (s.holds l = 0)
    | .faa _ :: _ => true
    | .cas _ _ _ :: _ => true
    | _ => false

/-- The state after the label of the state returned `v` (`Condpor.LState.next`). -/
def next (s : XState Q) (v : Option Val) : XState Q :=
  match s.phase with
  | .acquire l => ⟨s.ops, Function.update s.holds l 1, .ready⟩
  | .exw _ _ => ⟨s.ops, s.holds, .ready⟩
  | .blocking => s
  | .ready =>
    match s.ops with
    | [] => s
    | .lock l :: rest =>
      if s.holds l = 0 then
        (if v = some 0 then ⟨rest, s.holds, .acquire l⟩ else ⟨rest, s.holds, .blocking⟩)
      else ⟨rest, Function.update s.holds l (s.holds l + 1), .ready⟩
    | .tryLock l k :: rest =>
      if s.holds l = 0 then
        (if v = some 0 then ⟨rest, s.holds, .acquire l⟩ else ⟨rest.drop k, s.holds, .ready⟩)
      else ⟨rest, Function.update s.holds l (s.holds l + 1), .ready⟩
    | .unlock l :: rest =>
      if s.holds l = 0 then ⟨rest, s.holds, .ready⟩
      else ⟨rest, Function.update s.holds l (s.holds l - 1), .ready⟩
    | .faa x :: rest =>
      match v with
      | some n => ⟨rest, s.holds, .exw x (n + 1)⟩
      | none => ⟨rest, s.holds, .ready⟩
    | .cas x a b :: rest => if v = some a then ⟨rest, s.holds, .exw x b⟩ else ⟨rest, s.holds, .ready⟩
    | _ :: rest => ⟨rest, s.holds, .ready⟩

end XState

/-- The state of the thread with the calls `ops` after the trace `u`. -/
def xState (ops : List (XOp Q)) (u : List (Option Val)) : XState Q :=
  u.foldl XState.next ⟨ops, fun _ => 0, .ready⟩

/-- The program of the threads `threads` with the calls `code`, cut at `n` labels per thread
(`Condpor.lockSys`).

Unlike `Condpor.lockSys`, whose initial memory is `0`, the initial memory `init` is a parameter,
and nothing stops `rd`, `wr`, `faa`, `cas` or `msg` calls from accessing a lock location: a lock
may start held, or be overwritten by an ordinary write. The corollaries for `lockSysX` are
therefore statements about the search (soundness, completeness, uniqueness, the exits) for every
such program; they do not state mutual exclusion, which holds only under conditions on `init` and
on the other accesses to lock locations. -/
def lockSysX (threads : List Tid) (hnd : threads.Nodup) (code : Tid → List (XOp Q))
    (init : Loc → Val) (n : ℕ) : XProg Q :=
  mkXProgX threads hnd (fun t u => (xState (code t) u).act) (fun t u => (xState (code t) u).isEx)
    init n

theorem lockSysX_bounded (threads : List Tid) (hnd : threads.Nodup) (code : Tid → List (XOp Q))
    (init : Loc → Val) (n : ℕ) : (lockSysX threads hnd code init n).Bounded n :=
  mkXProgX_bounded _ _ _ _ _ _

/-! ### Witness programs (thread order `0, 1, 2`; location `0`, initially `0`)

Each docstring gives the hand-derived number of terminal graphs. -/

namespace ExclWitness

open Must (VPred)

/-- A blocking receive with any value. -/
def recvB : XOp VPred := .msg (.recv ⟨.asyn, true⟩ .any)
/-- A non-blocking receive with any value. -/
def recvNB : XOp VPred := .msg (.recv ⟨.asyn, false⟩ .any)
/-- An asynchronous send of `v` to `t`. -/
def send (t : Tid) (v : Val) : XOp VPred := .msg (.send .asyn t v)

/-- A program of up to three threads, each at most `n = 6` labels. -/
def prog3 (c : List (List (XOp VPred))) : XProg VPred :=
  lockSysX [0, 1, 2] (by decide) (fun t => c.getD t []) (fun _ => 0) 6

/-- XW1: two fetch-and-adds (hand-derived: 2 terminal graphs). -/
def XW1 := prog3 [[.faa 0], [.faa 0]]
/-- XW2: `x := 5 ‖ faa ‖ faa`, the collision (hand-derived: 6 terminal graphs). -/
def XW2 := prog3 [[.wr 0 5], [.faa 0], [.faa 0]]
/-- XW3: `faa ‖ read ‖ faa` (hand-derived: 6 terminal graphs). -/
def XW3 := prog3 [[.faa 0], [.rd 0], [.faa 0]]
/-- XW4: three fetch-and-adds (hand-derived: 6 terminal graphs). -/
def XW4 := prog3 [[.faa 0], [.faa 0], [.faa 0]]
/-- XW5: a pending read whose mate is deleted by a write revisit (hand-derived: 2 terminal graphs). -/
def XW5 := prog3 [[.faa 0], [.wr 0 1]]
/-- XW6: the mate rule after a revisit, against a receive that became usable (hand-derived: 2 terminal graphs). -/
def XW6 := prog3 [[recvB, recvB], [.faa 0], [send 0 1, .wr 0 5]]
/-- XW7: a failed compare-and-swap has no mate (hand-derived: 2 terminal graphs). -/
def XW7 := prog3 [[.cas 0 0 1], [.wr 0 2]]
/-- XW8: two threads `lock; unlock` (hand-derived: 4 terminal graphs). -/
def XW8 := prog3 [[.lock 0, .unlock 0], [.lock 0, .unlock 0]]
/-- XW9: a lock and a message across the critical section, with a deferred receive (hand-derived: 2 terminal graphs). -/
def XW9 := prog3 [[recvB, .lock 0, .unlock 0], [.lock 0, send 0 0, .unlock 0]]
/-- XW10: a send revisit deletes a whole pair (hand-derived: 2 terminal graphs). -/
def XW10 := prog3 [[recvNB], [.faa 0], [send 0 0]]
/-- XW11: two locations; the receive enables the second pair after the first one completed
(hand-derived: one terminal graph). -/
def XW11 := prog3 [[recvB, .faa 1], [.faa 0, send 0 0]]
/-- XW12: a re-entrant lock in one thread (hand-derived: one terminal graph). -/
def XW12 := prog3 [[.lock 0, .lock 0, .unlock 0, .unlock 0]]
/-- XW13: a retried `tryLock` against a plain write of `0`, location `0` initially `1` (held),
cut at `4` labels per thread (hand-derived: 3 terminal graphs). -/
def XW13 : XProg VPred :=
  lockSysX [0, 1] (by decide) (fun t => [[.tryLock 0 0, .tryLock 0 0], [.wr 0 0]].getD t [])
    (fun x => if x = 0 then 1 else 0) 4

end ExclWitness

end Mixed.Pf
