import Mazurkiewicz.Mixed.Explore
import Mazurkiewicz.Mixed.Oracle

/-!
# Mixed reference explorer: hand witnesses K1-K12 and the negative controls (`Witness`)

Thread order T0, T1, T2, tie
`least` unless stated; events `t.i`; `x` starts at 0.

## Hand derivation (written before the first evaluation)

Operational (O) is the set of SC/asyn behaviours; explorer (X) is the run under T0,T1,T2/least.
"rv" = guard-passing revisits `(r by e, D)`.

* K1. O: T0 loads init (before T2's store) or 2.0; either branch sends (1,0); T1 receives it;
  store co-pred init. 2 graphs. X: 0.0 L[init], 0.1 S, 1.0 R[0.1], 2.0 W1; the store revisits
  0.0 with D={0.1,1.0}: send 0.1 unread in prev={0.0,0.1}; 1.0 reads tie(prev\1.0)=0.1;
  0.0 reads maxWrite(∅)=init. Then 0.1, 1.0 re-added. rv = [(0.0 by 2.0, {0.1,1.0})].
* K2. O: R[bot|2.0] × L[init|0.1] = 4 (store after the receive, load before or after it).
  X: R[bot], W1, then L[init] or L[0.1], then S. From L[init] the revisit of 0.0 fails
  (1.0 reads init, maxWrite of {0.0,0.1} is 0.1); from L[0.1] it passes with D={0.1,1.0},
  giving R[2.0] then W1 and L[init|0.1]. 4 graphs; rv = [(0.0 by 2.0, {0.1,1.0})].
* K3. O: T0 waits for 2.1, so 2.0 < 2.1 < 0.0 < 0.1 and 0.1 reads 2.0 (L[init] would close
  0.1 →fr 2.0 →po 2.1 →rf 0.0 →po 0.1); 1.0 L[init|2.0]. 2 graphs. X: T0 not usable; 1.0
  L[init]; 2.0 W1 revisits 1.0 with D={} (maxWrite(∅)=init); 2.1 S; 0.0 R[2.1]; 0.1 L[2.0].
  Order of the L[init] run: 1.0, 2.0, 2.1, 0.0, 0.1. rv = [(1.0 by 2.0, {})].
* K4. O: L[init|1.1] × R[bot|2.0] = 4. X: 0.0 L[init], 1.0 R[bot], 1.1 W1:
  (A) 1.1 revisits 0.0, D={} (1.0 is po-before 1.1). nr branch: 2.0 S; (B) 2.0 revisits 1.0,
  D={1.1}: 1.1 unread and co-max in prev={0.0,1.0,1.1}, 1.0 reads bot; then 1.1 again and
  (C) 1.1 revisits 0.0, D={} (1.0, 2.0 porf-before 1.1). Branch A: 2.0 S; the candidate
  (1.0 by 2.0, D={1.1}) fails: 0.0 ∈ prev reads 1.1. rv = [A, B, C] = 3, all source-closed.
  Under `noReader` the fourth passes; its K = {0.0, 1.0} has 0.0 reading the deleted 1.1, so
  `rewiringClosedB` (every kept event other than r has its source in K) is false and the successor is not well-formed: end to end the same 4 graphs.
* K5. O: W < S < R < L, so L[0.0]; 1 graph. X: L[init] closes 1.1 →fr 0.0 →po 0.1 →rf 1.0
  →po 1.1; only L[0.0]. `noMemEdges` drops fr: the extra graph with 1.1 L[init].
* K6. O: the receive takes 0.0, 0.1 or 2.0: 3 graphs. X: 0.0 S, 0.1 S, R[0.0|0.1], 2.0 S; the
  revisit of 1.0 by 2.0 (D={}) passes iff 1.0 reads tie({0.0,0.1}) = 0.0 under least (0.1
  under greatest; ctx: context size 2, even, least). rv = [(1.0 by 2.0, {})]. `badCanon`
  passes it from both: R[2.0] twice.
* K7. O: 1 graph, 0.0 R[1.0]. X: T0 not usable; 1.0 S; then T0 usable: 0.0; then 1.1.
  Insertion order 1.0, 0.0, 1.1.
* K8. O: load before the store: L[init], value 0, done; after: L[1.0], value 1, 0.1 E. 2.
  X: L[init], W1 revisits 0.0 (D={}), then 0.1 E. rv = [(0.0 by 1.0, {})].
* K9. C0 then W1[init], or C1. 2. K10. R[bot] or R[1.0] (value 1 accepted by *); rv =
  [(0.0 by 1.0, {})]. 2. K11. {0.0 B, 1.0 W1[init]}. 1. K12. two co orders. 2. No rv in K5,
  K7, K9, K11, K12.
-/

namespace Mixed.Witness


open Code

/-! ### Signature entries -/

def ini : SigSrc := .init
def bot : SigSrc := .bot
def e (t i : Nat) : SigSrc := .ev (t, i)
def ld (t i : Nat) (s : SigSrc) : SigEv := ((t, i), .load, s)
def st (t i v : Nat) (s : SigSrc) : SigEv := ((t, i), .store v, s)
def sd (t i d v : Nat) : SigEv := ((t, i), .send d v, .none)
def rb (t i : Nat) (s : SigSrc) : SigEv := ((t, i), .recvB .any, s)
def rn (t i : Nat) (s : SigSrc) : SigEv := ((t, i), .recvNB .any, s)
def ch (t i v : Nat) : SigEv := ((t, i), .choose, .val v)
def bl (t i : Nat) : SigEv := ((t, i), .block, .none)
def er (t i : Nat) : SigEv := ((t, i), .error, .none)

/-! ### Checks -/

def fuel : Nat := 100000

def rep (V : Variant := .ref) (k : TieK := .least) (P : Prog) (order : List Nat := [0, 1, 2]) :
    St :=
  explore V k P (order.filter (· < P.codes.size)) fuel

/-- Same set, as sorted signatures. -/
def sameSet (a b : List Sig) : Bool :=
  let a := a.map Sig.ofList
  let b := b.map Sig.ofList
  a.all b.contains && b.all a.contains

/-- The explorer reports exactly `exp`, each once, cleanly (no dead end, repeated visit or
exhaustion). -/
def exOk (s : St) (exp : List Sig) : Bool :=
  let r := s.reports.toList
  sameSet r exp && r.length == exp.length && r.eraseDups.length == r.length &&
    s.dead == 0 && s.repeated == 0 && !s.exhausted

/-- The oracle gives exactly `exp`. -/
def orOk (P : Prog) (exp : List Sig) : Bool :=
  let o := oracleSigs fuel P
  !o.exhausted && sameSet o.sigs.toList exp && o.sigs.size == exp.length

/-- Every thread order and tie gives exactly `exp`, each once. -/
def allOk (P : Prog) (exp : List Sig) : Bool :=
  (perms (List.range P.codes.size)).all fun o =>
    [TieK.least, .greatest, .ctx].all fun k => exOk (explore .ref k P o fuel) exp

/-- The guard-passing revisits, as a multiset of `(r, e, D)`. -/
def rvIs (s : St) (exp : List (EvId × EvId × List EvId)) : Bool :=
  let r := s.rvs.toList.map fun v => (v.r, v.e, v.del)
  r.length == exp.length && exp.all fun x => r.count x == exp.count x

/-! ### Programs -/

def K1 : Prog := ⟨#[load (send 1 0 .done) (send 1 0 .done), recvB .any .done .done, store 1 .done]⟩
def K2 : Prog := ⟨#[recvNB .any (store 1 .done) (store 1 .done) (store 1 .done), load .done .done,
  send 0 0 .done]⟩
def K3 : Prog := ⟨#[recvB .any (load .done .done) (load .done .done), load .done .done,
  store 1 (send 0 0 .done)]⟩
def K4 : Prog := ⟨#[load .done .done, recvNB .any (store 1 .done) (store 1 .done) (store 1 .done),
  send 1 0 .done]⟩
def K5 : Prog := ⟨#[store 1 (send 1 0 .done), recvB .any (load .done .done) (load .done .done)]⟩
def K6 : Prog := ⟨#[send 1 0 (send 1 1 .done), recvB .any .done .done, send 1 0 .done]⟩
def K7 : Prog := ⟨#[recvB .any .done .done, send 0 0 (store 1 .done)]⟩
def K8 : Prog := ⟨#[load .done .error, store 1 .done]⟩
def K9 : Prog := ⟨#[choose (store 1 .done) .done]⟩
def K10 : Prog := ⟨#[recvNB .any .done .done .done, send 0 1 .done]⟩
def K11 : Prog := ⟨#[.block, store 1 .done]⟩
def K12 : Prog := ⟨#[store 1 .done, store 0 .done]⟩

/-! ### Expected signatures (hand-written) -/

def X1 : List Sig := [ini, e 2 0].map fun s => [ld 0 0 s, sd 0 1 1 0, rb 1 0 (e 0 1), st 2 0 1 ini]
def X2 : List Sig := [bot, e 2 0].flatMap fun r => [ini, e 0 1].map fun l =>
  [rn 0 0 r, st 0 1 1 ini, ld 1 0 l, sd 2 0 0 0]
def X3 : List Sig := [ini, e 2 0].map fun l =>
  [rb 0 0 (e 2 1), ld 0 1 (e 2 0), ld 1 0 l, st 2 0 1 ini, sd 2 1 0 0]
def X4 : List Sig := [ini, e 1 1].flatMap fun l => [bot, e 2 0].map fun r =>
  [ld 0 0 l, rn 1 0 r, st 1 1 1 ini, sd 2 0 1 0]
def X5 : List Sig := [[st 0 0 1 ini, sd 0 1 1 0, rb 1 0 (e 0 1), ld 1 1 (e 0 0)]]
def X6 : List Sig := [e 0 0, e 0 1, e 2 0].map fun r =>
  [sd 0 0 1 0, sd 0 1 1 1, rb 1 0 r, sd 2 0 1 0]
def X7 : List Sig := [[rb 0 0 (e 1 0), sd 1 0 0 0, st 1 1 1 ini]]
def X8 : List Sig := [[ld 0 0 ini, st 1 0 1 ini], [ld 0 0 (e 1 0), er 0 1, st 1 0 1 ini]]
def X9 : List Sig := [[ch 0 0 0, st 0 1 1 ini], [ch 0 0 1]]
def X10 : List Sig := [[rn 0 0 bot, sd 1 0 0 1], [rn 0 0 (e 1 0), sd 1 0 0 1]]
def X11 : List Sig := [[bl 0 0, st 1 0 1 ini]]
def X12 : List Sig := [[st 0 0 1 ini, st 1 0 0 (e 0 0)], [st 0 0 1 (e 1 0), st 1 0 0 ini]]

/-! ### Witness guards: explorer (T0,T1,T2/least), oracle, all orders and ties -/

#guard exOk (rep (P := K1)) X1 && orOk K1 X1 && allOk K1 X1
#guard exOk (rep (P := K2)) X2 && orOk K2 X2 && allOk K2 X2
#guard exOk (rep (P := K3)) X3 && orOk K3 X3 && allOk K3 X3
#guard exOk (rep (P := K4)) X4 && orOk K4 X4 && allOk K4 X4
#guard exOk (rep (P := K5)) X5 && orOk K5 X5 && allOk K5 X5
#guard exOk (rep (P := K6)) X6 && orOk K6 X6 && allOk K6 X6
#guard exOk (rep (P := K7)) X7 && orOk K7 X7 && allOk K7 X7
#guard exOk (rep (P := K8)) X8 && orOk K8 X8 && allOk K8 X8
#guard exOk (rep (P := K9)) X9 && orOk K9 X9 && allOk K9 X9
#guard exOk (rep (P := K10)) X10 && orOk K10 X10 && allOk K10 X10
#guard exOk (rep (P := K11)) X11 && orOk K11 X11 && allOk K11 X11
#guard exOk (rep (P := K12)) X12 && orOk K12 X12 && allOk K12 X12

/-! ### Revisits that pass the guards, and insertion orders -/

#guard rvIs (rep (P := K1)) [((0, 0), (2, 0), [(0, 1), (1, 0)])]
#guard rvIs (rep (P := K2)) [((0, 0), (2, 0), [(0, 1), (1, 0)])]
#guard rvIs (rep (P := K3)) [((1, 0), (2, 0), [])]
#guard rvIs (rep (P := K4)) [((0, 0), (1, 1), []), ((1, 0), (2, 0), [(1, 1)]), ((0, 0), (1, 1), [])]
#guard (rep (P := K4)).rvs.all (·.closed)
#guard rvIs (rep (P := K6)) [((1, 0), (2, 0), [])]
#guard rvIs (rep (k := .greatest) (P := K6)) [((1, 0), (2, 0), [])]
#guard rvIs (rep (P := K8)) [((0, 0), (1, 0), [])]
#guard rvIs (rep (P := K10)) [((0, 0), (1, 0), [])]
#guard [K5, K7, K9, K11, K12].all fun P => rvIs (rep (P := P)) []
-- K3: deferral of T0 in the L[init] run
#guard (rep (P := K3)).orders.contains [(1, 0), (2, 0), (2, 1), (0, 0), (0, 1)]
-- K7: first-usable insertion order (a usable receive of a lower thread runs first)
#guard (rep (P := K7)).orders.toList == [[(1, 0), (0, 0), (1, 1)]]
-- K6: from which source the revisit passes: under least the predecessor has 1.0 R[0.0], under
-- greatest 1.0 R[0.1]; ctx (context size 2, even) behaves as least
#guard (rep (P := K6)).rvs.toList.map (fun v => (v.r, v.e, v.old)) == [((1, 0), (2, 0), e 0 0)]
#guard (rep (k := .greatest) (P := K6)).rvs.toList.map (fun v => (v.r, v.e, v.old)) ==
  [((1, 0), (2, 0), e 0 1)]
#guard (rep (k := .ctx) (P := K6)).rvs.toList.map (fun v => (v.r, v.e, v.old)) ==
  [((1, 0), (2, 0), e 0 0)]

/-! ### Negative controls: each must be killed -/

-- badCanon: K6 under least reports R[2.0] twice
#guard !(rep (V := .badCanon) (P := K6)).exhausted &&
  (rep (V := .badCanon) (P := K6)).reports.toList.count
    (Sig.ofList [sd 0 0 1 0, sd 0 1 1 1, rb 1 0 (e 2 0), sd 2 0 1 0]) == 2
-- the duplicate comes from the two predecessors R[0.0] and R[0.1]
#guard ((rep (V := .badCanon) (P := K6)).rvs.toList.map (·.old)) == [e 0 0, e 0 1]
-- noMemEdges: K5 gets the extra graph with 1.1 L[init]
#guard !(rep (V := .noMemEdges) (P := K5)).exhausted &&
  (rep (V := .noMemEdges) (P := K5)).reports.toList.contains
  (Sig.ofList [st 0 0 1 ini, sd 0 1 1 0, rb 1 0 (e 0 1), ld 1 1 ini])
#guard !orOk K5 (rep (V := .noMemEdges) (P := K5)).reports.toList
-- noReader: K4's guard-passing revisit candidates are 3 (ref) and 4 (mutant); the extra one is
-- the candidate that a send-only `base_closed` would accept, and it fails the rewiring check (0.0 reads the deleted 1.1)
#guard (rep (P := K4)).rvs.size == 3 && ((rep (P := K4)).rvs.filter (!·.closed)).size == 0
#guard (rep (V := .noReader) (P := K4)).rvs.size == 4
#guard ((rep (V := .noReader) (P := K4)).rvs.filter (!·.closed)).toList.map
  (fun v => (v.r, v.e, v.del)) == [((1, 0), (2, 0), [(1, 1)])]
-- noReader end to end on K4 is masked: the same 4 graphs, each once
#guard exOk (rep (V := .noReader) (P := K4)) X4

end Mixed.Witness
