import Mazurkiewicz.Mixed.Proof.ExclLock

/-!
# Mixed with ordered messages per model: witness programs

Programs of up to three threads (thread order `0, 1, 2`), at most six labels per thread, location
`0` initially `0`. Each witness is a program with exclusive accesses (`XProg`, built with
`ExclWitness.prog3`, or with `mkXProgX` for PW10); the witnesses without locks have no exclusive
access, and `PWi m` is the plain program of `PWiX m`. A witness with a parameter `m : Comm` uses
the model `m` for all its messages.

Each docstring gives the hand-derived number of terminal graphs under `Model.mix` (`asyn`
unordered, `p2p` FIFO per sender and destination, `cd` causally ordered): for a parametric witness
the numbers for `m = asyn / p2p / cd`.
-/

set_option linter.style.longLine false

namespace Mixed.Pf.MixWitness

open Mixed.Pf
open Must (VPred)

/-- A receive of the model `m`, blocking if `b`, with the predicate `p`. -/
def recvM (m : Comm) (b : Bool) (p : VPred := .any) : XOp VPred := .msg (.recv ⟨m, b⟩ p)

/-- A send of the model `m` of the value `v` to the thread `t`. -/
def sendM (m : Comm) (t : Tid) (v : Val) : XOp VPred := .msg (.send m t v)

/-- PW1, one channel: `recv; recv ‖ send(0,1); send(0,2)` (hand-derived: 2 / 1 / 1). -/
def PW1X (m : Comm) := ExclWitness.prog3 [[recvM m true, recvM m true], [sendM m 0 1, sendM m 0 2]]

/-- PW2, two senders to one receiver: `recv; recv ‖ send(0,1) ‖ send(0,2)` (hand-derived:
2 / 2 / 2). -/
def PW2X (m : Comm) := ExclWitness.prog3 [[recvM m true, recvM m true], [sendM m 0 1], [sendM m 0 2]]

/-- PW3, a selective receive skips a send: `recv{2} ‖ send(0,1); send(0,2)` (hand-derived:
1 / 1 / 1). -/
def PW3X (m : Comm) := ExclWitness.prog3 [[recvM m true (.fin {2})], [sendM m 0 1, sendM m 0 2]]

/-- PW4, a revisit rejected by the order: `recv ‖ send(0,1); send(0,2)` (hand-derived:
2 / 1 / 1). -/
def PW4X (m : Comm) := ExclWitness.prog3 [[recvM m true], [sendM m 0 1, sendM m 0 2]]

/-- PW5, two senders ordered through memory: `recv; recv ‖ send(0,1); x := 1 ‖ r := x; send(0,2)`
(hand-derived: 4 / 4 / 3; under `cd`, `r = 1` orders the two sends). -/
def PW5X (m : Comm) :=
  ExclWitness.prog3 [[recvM m true, recvM m true], [sendM m 0 1, .wr 0 1], [.rd 0, sendM m 0 2]]

/-- PW6, `asyn` and `p2p` messages from one sender:
`recv_p2p; recv_asyn ‖ send_asyn(0,1); send_p2p(0,2); send_asyn(0,3)` (hand-derived: 2). -/
def PW6X := ExclWitness.prog3 [[recvM .p2p true, recvM .asyn true],
  [sendM .asyn 0 1, sendM .p2p 0 2, sendM .asyn 0 3]]

/-- PW7, a non-blocking receive: `recv_nb ‖ send(0,1); send(0,2)` (hand-derived: 3 / 2 / 2). -/
def PW7X (m : Comm) := ExclWitness.prog3 [[recvM m false], [sendM m 0 1, sendM m 0 2]]

/-- PW8, two senders interleaved: `recv; recv; recv ‖ send(0,1); send(0,2) ‖ send(0,3)`
(hand-derived: 6 / 3 / 3). -/
def PW8X (m : Comm) := ExclWitness.prog3
  [[recvM m true, recvM m true, recvM m true], [sendM m 0 1, sendM m 0 2], [sendM m 0 3]]

/-- PW9, one sender, two destinations: `recv ‖ send(0,1); send(2,2); send(0,3) ‖ recv`
(hand-derived: 2 / 1 / 1). -/
def PW9X (m : Comm) := ExclWitness.prog3
  [[recvM m true], [sendM m 0 1, sendM m 2 2, sendM m 0 3], [recvM m true]]

/-- The table of PW10: thread `0` reads `x`, sends the value read to thread `1`, then sends `1`
to thread `1`; thread `1` receives a message with value `1`; thread `2` writes `x := 1`. -/
def pw10Tab (m : Comm) : Tid → List (Option Val) → Option (Lab VPred)
  | 0, [] => some (.mem (.read 0))
  | 0, [some a] => some (.msg (.send m 1 a))
  | 0, [_, _] => some (.msg (.send m 1 1))
  | 1, [] => some (.msg (.recv ⟨m, true⟩ (.fin {1})))
  | 2, [] => some (.mem (.write 0 1))
  | _, _ => none

/-- PW10, a write revisit changes which send is deliverable:
`a := x; send(1,a); send(1,1) ‖ recv{1} ‖ x := 1` (hand-derived: 3 / 2 / 2). -/
def PW10X (m : Comm) : XProg VPred :=
  mkXProgX [0, 1, 2] (by decide) (pw10Tab m) (fun _ _ => false) (fun _ => 0) 6

/-- PW11, two senders ordered only by coherence:
`recv; recv ‖ send(0,1); x := 1 ‖ x := 2; send(0,2)` (hand-derived: 4 / 4 / 4). -/
def PW11X (m : Comm) :=
  ExclWitness.prog3 [[recvM m true, recvM m true], [sendM m 0 1, .wr 0 1], [.wr 0 2, sendM m 0 2]]

/-- PW12, two senders ordered by a relayed message:
`recv; recv ‖ send(0,1); send(2,9) ‖ recv; send(0,2)` (hand-derived: 2 / 2 / 1). -/
def PW12X (m : Comm) := ExclWitness.prog3
  [[recvM m true, recvM m true], [sendM m 0 1, sendM m 2 9], [recvM m true, sendM m 0 2]]

/-- PW13, a write revisit orders two sends: `recv; recv ‖ r := x; send(0,2) ‖ send(0,1); x := 1`.
The read of thread `1` is explored first reading `0`; the write of thread `2` revisits it, and
reading `1` puts `send(0,1)` causally before `send(0,2)` (hand-derived: 4 / 4 / 3). -/
def PW13X (m : Comm) :=
  ExclWitness.prog3 [[recvM m true, recvM m true], [.rd 0, sendM m 0 2], [sendM m 0 1, .wr 0 1]]

/-- PW14, `asyn` and `p2p` between one pair of threads:
`recv_asyn; recv_asyn; recv_p2p ‖ send_p2p(0,1); send_asyn(0,2); send_asyn(0,3)` (hand-derived: 2;
the `asyn` sends are unordered). -/
def PW14X := ExclWitness.prog3 [[recvM .asyn true, recvM .asyn true, recvM .p2p true],
  [sendM .p2p 0 1, sendM .asyn 0 2, sendM .asyn 0 3]]

/-- PW15, `p2p` and `cd` sends to one receiver: `recv_cd; recv_cd; recv_p2p; recv_p2p ‖
send_cd(0,1); send_p2p(0,5); send_p2p(2,9) ‖ recv_p2p; send_cd(0,2); send_p2p(0,6)`. Thread `2`
receives `send_p2p(2,9)`, so `send_cd(0,1)` is causally before `send_cd(0,2)` (one order of the
`cd` receives), while `send_p2p(0,5)` and `send_p2p(0,6)` have different senders (two orders)
(hand-derived: 2). -/
def PW15X := ExclWitness.prog3
  [[recvM .cd true, recvM .cd true, recvM .p2p true, recvM .p2p true],
   [sendM .cd 0 1, sendM .p2p 0 5, sendM .p2p 2 9], [recvM .p2p true, sendM .cd 0 2, sendM .p2p 0 6]]

/-- PW16, `asyn` and `cd` sends to one receiver: `recv_cd; recv_cd; recv_asyn; recv_asyn ‖
send_cd(0,1); send_asyn(0,7); send_asyn(2,9) ‖ recv_asyn; send_cd(0,2); send_asyn(0,8)`. The
`asyn` message to thread `2` orders the `cd` sends (one order), the `asyn` sends to thread `0` are
unordered (two orders) (hand-derived: 2). -/
def PW16X := ExclWitness.prog3
  [[recvM .cd true, recvM .cd true, recvM .asyn true, recvM .asyn true],
   [sendM .cd 0 1, sendM .asyn 0 7, sendM .asyn 2 9],
   [recvM .asyn true, sendM .cd 0 2, sendM .asyn 0 8]]

/-- OW1, two coherence orders at location `2`: `x2 := 1 ‖ x2 := 2` (hand-derived: 2). -/
def OW1X := ExclWitness.prog3 [[.wr 2 1], [.wr 2 2]]

/-- LW1, a lock orders two sends: `recv; recv ‖ lock; send(0,1); unlock ‖ lock; send(0,2);
unlock` (hand-derived: 6 / 6 / 4; two acquisition orders and two blocked acquisitions; under `cd`
each acquisition order orders the sends). -/
def LW1X (m : Comm) : XProg VPred :=
  ExclWitness.prog3 [[recvM m true, recvM m true], [.lock 0, sendM m 0 1, .unlock 0],
    [.lock 0, sendM m 0 2, .unlock 0]]

/-- LW2, a lock orders two sends in one acquisition order only: `recv; recv ‖ send(0,1); lock;
unlock ‖ lock; unlock; send(0,2)` (hand-derived: 7 / 7 / 6). -/
def LW2X (m : Comm) : XProg VPred :=
  ExclWitness.prog3 [[recvM m true, recvM m true], [sendM m 0 1, .lock 0, .unlock 0],
    [.lock 0, .unlock 0, sendM m 0 2]]

/-- The parametric witnesses with their hand-derived numbers for `asyn`, `p2p`, `cd`. -/
def parW : List (String × (Comm → XProg VPred) × Nat × Nat × Nat) :=
  [("PW1", PW1X, 2, 1, 1), ("PW2", PW2X, 2, 2, 2), ("PW3", PW3X, 1, 1, 1), ("PW4", PW4X, 2, 1, 1),
   ("PW5", PW5X, 4, 4, 3), ("PW7", PW7X, 3, 2, 2), ("PW8", PW8X, 6, 3, 3), ("PW9", PW9X, 2, 1, 1),
   ("PW10", PW10X, 3, 2, 2), ("PW11", PW11X, 4, 4, 4), ("PW12", PW12X, 2, 2, 1),
   ("PW13", PW13X, 4, 4, 3)]

/-- The parametric witnesses with locks. -/
def parL : List (String × (Comm → XProg VPred) × Nat × Nat × Nat) :=
  [("LW1", LW1X, 6, 6, 4), ("LW2", LW2X, 7, 7, 6)]

/-- The witnesses with fixed models. -/
def fixW : List (String × XProg VPred × Nat) :=
  [("PW6", PW6X, 2), ("PW14", PW14X, 2), ("PW15", PW15X, 2), ("PW16", PW16X, 2), ("OW1", OW1X, 2)]

/-- All witnesses without locks, one row per model: name, program, hand-derived number. -/
def plainW : List (String × XProg VPred × Nat) :=
  (parW.flatMap fun (n, P, a, p, c) =>
    [(s!"{n}-asyn", P .asyn, a), (s!"{n}-p2p", P .p2p, p), (s!"{n}-cd", P .cd, c)]) ++ fixW

/-- The witnesses with locks and XW1–XW13. -/
def exclW : List (String × XProg VPred × Nat) :=
  (parL.flatMap fun (n, P, a, p, c) =>
    [(s!"{n}-asyn", P .asyn, a), (s!"{n}-p2p", P .p2p, p), (s!"{n}-cd", P .cd, c)]) ++
  [("XW1", ExclWitness.XW1, 2), ("XW2", ExclWitness.XW2, 6), ("XW3", ExclWitness.XW3, 6),
   ("XW4", ExclWitness.XW4, 6), ("XW5", ExclWitness.XW5, 2), ("XW6", ExclWitness.XW6, 2),
   ("XW7", ExclWitness.XW7, 2), ("XW8", ExclWitness.XW8, 4), ("XW9", ExclWitness.XW9, 2),
   ("XW10", ExclWitness.XW10, 2), ("XW11", ExclWitness.XW11, 1), ("XW12", ExclWitness.XW12, 1),
   ("XW13", ExclWitness.XW13, 3)]

end Mixed.Pf.MixWitness
