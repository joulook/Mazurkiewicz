import Mazurkiewicz.Mixed.Base
import Std.Data.HashSet

/-!
# Mixed reference explorer: the operational oracle (`Oracle`)

An independent operational semantics of SC shared memory (one location `x`, initially 0) and
asynchronous messages (an unordered bag of unconsumed sends). It imports `Base` only: from the
explorer it shares nothing but `Code.step` (the next action after a trace), `Pred.mem`, the
types and the signature format. Enabledness (which thread moves, whether a receive can take a
message: destination and predicate test), source selection and termination are coded here.

Every interleaving is run depth-first (no state merging). A terminal state is one in which no
live thread has a move; its record, sorted, is a `Sig`. The record of a store is its previous
last writer (its coherence predecessor), of a load the last writer, of a receive the consumed
send or `⊥`, of a choice its value.
-/

namespace Mixed

namespace Oracle

/-- Status of a thread. -/
inductive Status
  | live
  | stopped
  deriving DecidableEq, BEq, Inhabited

/-- Per-thread state: code, trace of returned values, status. The event counter is the trace
length. -/
structure OThread where
  code : Code
  trace : List (Option Val) := []
  status : Status := .live
  deriving Inhabited

/-- A message in the bag. -/
structure Msg where
  id : EvId
  dst : Tid
  val : Val
  deriving BEq, Inhabited

/-- Oracle state. -/
structure OState where
  threads : Array OThread
  /-- the value of `x` -/
  x : Val := 0
  /-- the last writer of `x` -/
  lastW : SigSrc := .init
  bag : List Msg := []
  record : List SigEv := []
  deriving Inhabited

/-- Remove the first occurrence of a message. -/
def removeMsg (m : Msg) : List Msg → List Msg
  | [] => []
  | a :: t => if a == m then t else a :: removeMsg m t

/-- The moves of thread `t` in state `s`. -/
def moves (s : OState) (t : Tid) : List OState :=
  let th := s.threads[t]!
  if th.status != .live then [] else
  let id : EvId := (t, th.trace.length)
  let upd (th' : OThread) (s' : OState) : OState := { s' with threads := s.threads.set! t th' }
  match th.code.step th.trace with
  | none => []
  | some a =>
    let rec1 (src : SigSrc) : List SigEv := s.record ++ [(id, a, src)]
    let adv (r : Option Val) : OThread := { th with trace := th.trace ++ [r] }
    match a with
    | .store v =>
      [upd (adv none) { s with x := v, lastW := .ev id, record := rec1 s.lastW }]
    | .send d v =>
      [upd (adv none) { s with bag := s.bag ++ [⟨id, d, v⟩], record := rec1 .none }]
    | .load =>
      [upd (adv (some s.x)) { s with record := rec1 s.lastW }]
    | .recvB p | .recvNB p =>
      let takes := (s.bag.filter fun m => m.dst == t && p.mem m.val).map fun m =>
        upd (adv (some m.val)) { s with bag := removeMsg m s.bag, record := rec1 (.ev m.id) }
      match a with
      | .recvNB _ => takes ++ [upd (adv none) { s with record := rec1 .bot }]
      | _ => takes
    | .choose =>
      [0, 1].map fun v => upd (adv (some v)) { s with record := rec1 (.val v) }
    | .block | .error =>
      [upd { (adv none) with status := .stopped } { s with record := rec1 .none }]

/-- Result of the oracle: the terminal signatures, expanded states, exhaustion. -/
structure Res where
  sigs : Std.HashSet Sig := {}
  states : Nat := 0
  exhausted : Bool := false
  deriving Inhabited

/-- Depth-first over all interleavings; `fuel` bounds the number of expanded states. The depth
argument bounds recursion; it is the fuel as well. -/
def run (fuel : Nat) : Nat → OState → Res → Res
  | 0, _, r => { r with exhausted := true }
  | n + 1, s, r =>
    if r.states ≥ fuel then { r with exhausted := true } else
    let r := { r with states := r.states + 1 }
    let ms := (List.range s.threads.size).flatMap (moves s)
    if ms.isEmpty then { r with sigs := r.sigs.insert (Sig.ofList s.record) }
    else ms.foldl (fun r s' => run fuel n s' r) r

end Oracle

/-- `oracleSigs fuelO P`: the terminal signatures of `P`, the number of expanded states, and
`exhaustedO` (more than `fuelO` states would be expanded). -/
def oracleSigs (fuelO : Nat) (P : Prog) : Oracle.Res :=
  Oracle.run fuelO fuelO { threads := P.codes.map fun c => { code := c } } {}

end Mixed
