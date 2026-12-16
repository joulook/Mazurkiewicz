import Mazurkiewicz.Mixed.Graph
import Std.Data.HashSet

/-!
# Mixed reference explorer: the reference explorer (`Explore`)

* `nextX`: the first usable next event in `threads` order; a `recvB` is usable iff some unread
  send of the graph is addressed to its thread with a value its predicate accepts.
* `succs`: per kind of the next event: load, each source `init` then the stores in
  `co` order; store, each `co` position (after `init`, then after each store in `co` order),
  then the write revisits; send, the plain addition, then the send revisits; receive,
  each send in insertion order (and `⊥` for `recvNB`); choose, 0 then 1; block, error, added.
  Every plain successor is kept iff `consB`.
* `RevCondX` (`revCond`) and `tie` (the identity of a consistent source, by the policy), with `del`, `prev` and the order of Must
  (`Must/Alg.lean:121-139`, `Must/ExploreC.lean:81`).
* `dfs fuel`: a global visit budget (one unit per visited configuration), counting reported graphs, repeated visits
  (equal signature), dead ends (a next event with no successor) and exhaustion.
-/

namespace Mixed

/-- Tie-break policies: least identity, greatest identity, or by the parity of the
context size (`ctx`, as Must's `parity`: even → least). -/
inductive TieK
  | least
  | greatest
  | ctx
  deriving DecidableEq, BEq, Repr, Inhabited

def TieK.str : TieK → String | .least => "least" | .greatest => "greatest" | .ctx => "ctx"

/-- Select among candidate identities, in a context of `n` events. -/
def select (k : TieK) (n : Nat) (ids : List EvId) : Option EvId :=
  let least := ids.foldl (fun o a => match o with
    | none => some a | some b => if idLe a b then some a else some b) none
  let greatest := ids.foldl (fun o a => match o with
    | none => some a | some b => if idLe b a then some a else some b) none
  match k with
  | .least => least
  | .greatest => greatest
  | .ctx => if n % 2 == 0 then least else greatest

namespace Graph

/-- The restriction to the events at the listed positions (in that order); `co` restricted. -/
def restrictPos (g : Graph) (keep : List Nat) : Graph :=
  let evs := (keep.map fun j => g.evs[j]!).toArray
  { evs := evs, co := g.co.filter fun id => evs.any (fun e => e.id == id) }

/-- Insert `id` into `co` immediately after `wp` (`none`: `init`, so first). -/
def insertAfter (wp : Option EvId) (id : EvId) (co : List EvId) : List EvId :=
  match wp with
  | none => id :: co
  | some p => co.foldr (fun a acc => if a == p then a :: id :: acc else a :: acc) []

/-- The rewiring check of a revisit (the local `noReader` test): every event of the kept
graph `K` other than the revisited event `r` has its store or send in `K`. `r` is exempt because
its old source is replaced by the revisiting event. This is weaker than literal source closure
of `K` (which would also require `r`'s old source); the final `consB` of a successor still
checks every source. -/
def rewiringClosedB (K : Graph) (r : EvId) : Bool :=
  K.evs.all fun e =>
    e.id == r ||
    (match e.mrf with
      | some (.w id) => K.evs.any (fun q => q.id == id)
      | _ => true) &&
    (match e.rf with
      | some (.snd id) => K.evs.any (fun q => q.id == id)
      | _ => true)

end Graph

open Graph

/-- The next event of thread `t`, if its code has a next action. -/
def nextOf (P : Prog) (g : Graph) (t : Tid) : Option XE :=
  match (P.codes.getD t .done).step (g.trace t) with
  | some a => some { tid := t, idx := g.cnt t, act := a }
  | none => none

/-- Usable (Must's Q7, coded here): a `recvB` needs an unread send to its thread with a value
its predicate accepts; every other event is usable. -/
def usable (g : Graph) (e : XE) : Bool :=
  match e.act with
  | .recvB p => g.evs.any fun s => match s.act with
    | .send d v => d == e.tid && p.mem v && !(g.isRead s.id)
    | _ => false
  | _ => true

/-- `nextX`: the first usable next event in thread order. -/
def nextX (P : Prog) (order : List Tid) (g : Graph) : Option XE :=
  order.findSome? fun t => match nextOf P g t with
    | some e => if usable g e then some e else none
    | none => none

/-! ### Tie and the revisit condition -/

/-- The consistent sources of the receive `e` added to `X` (eligibility by `consB`). -/
def cands (V : Variant) (X : Graph) (e : XE) : List EvId :=
  (X.evs.toList.filter XE.isSend).filterMap fun s =>
    if consB V { X with evs := X.evs.push { e with rf := some (.snd s.id) } } then some s.id
    else none

/-- `tie X e`: the identity of a send that `e` can read consistently in `X`, by the policy. -/
def tie (V : Variant) (k : TieK) (X : Graph) (e : XE) : Option EvId :=
  select k X.evs.size (cands V X e)

/-- The positions of `prev d e` for `d` at position `x` and the revisiting event at `l`:
`{q | pos q ≤ pos d ∨ porf q e}`. -/
def prevPos (m : Array Nat) (n x l : Nat) : List Nat :=
  (List.range n).filter fun j => j ≤ x || maskHas m j l

/-- `RevCondX H d e` for `d` at position `x`, `e` at the last position `l`; `m` are
the `porf` masks of `H`. -/
def revCond (V : Variant) (k : TieK) (H : Graph) (m : Array Nat) (x l : Nat) : Bool :=
  let d := H.evs[x]!
  let prev := prevPos m H.evs.size x l
  match d.act with
  | .recvNB _ => d.rf == some .bot
  | .recvB _ =>
    if V == .badCanon then
      match d.rf with
      | some (.snd id) => match H.find? id with
        | some s => XE.matchesR s d
        | none => false
      | _ => false
    else
      let X := H.restrictPos (prev.filter (· != x))
      match tie V k X d with
      | some id => d.rf == some (.snd id)
      | none => false
  | .choose => d.nd == some 0
  | .load =>
    -- `maxWrite` of `X_d`: the `co`-last store of `prev d e` other than `d`, else `init`
    let ws := (prev.filter (· != x)).filterMap fun j =>
      let q := H.evs[j]!
      if q.isStore then some q.id else none
    let mw : MSrc := match (H.co.filter ws.contains).getLast? with
      | some id => .w id
      | none => .init
    d.mrf == some mw
  | .store _ =>
    let noRead := V == .noReader || !(prev.any fun j => H.evs[j]!.mrf == some (.w d.id))
    let later := (H.co.dropWhile (· != d.id)).drop 1
    let coMax := !(prev.any fun j => later.contains H.evs[j]!.id)
    noRead && coMax
  | .send .. => !(prev.any fun j => H.evs[j]!.rf == some (.snd d.id))
  | _ => true

/-! ### Revisits -/

/-- A revisit candidate that passed the guards: the revisited event, the revisiting event, the
deleted set (sorted), `r`'s source in the predecessor configuration (`old`), and the rewiring
check `rewiringClosedB` of the kept graph (`closed`; not literal closure of `K`). -/
structure Rv where
  r : EvId
  e : EvId
  del : List EvId
  old : SigSrc
  closed : Bool
  deriving BEq, Repr, Inhabited

def Rv.str (v : Rv) : String :=
  s!"({v.r.1}.{v.r.2} by {v.e.1}.{v.e.2}, D={v.del.map fun (t, i) => s!"{t}.{i}"}, " ++
  s!"old={v.old.str}, closed={v.closed})"

/-- The revisits by the event at the last position of `H` (a store placed `co`-last, or a
send): for each earlier load (store) or matching receive (send) not `porf`-before it, the
guards on `H`, then the kept graph `K` and the successors. A store gives one successor per
position after `init` or after a store of `K`. -/
def revisits (V : Variant) (k : TieK) (H : Graph) : List Rv × List Graph := Id.run do
  let n := H.evs.size
  let l := n - 1
  let w := H.evs[l]!
  let m := porfMasks V H
  let mut rvs : Array Rv := #[]
  let mut out : Array Graph := #[]
  for pr in [0:l] do
    let r := H.evs[pr]!
    let target := if w.isStore then r.isLoad else (r.isRecv && XE.matchesR w r)
    if target && !(maskHas m pr l) then
      let del := (List.range l).filter fun j => pr < j && !(maskHas m j l)
      let guard := (pr :: del).all (fun x => revCond V k H m x l) && revCond V k H m l l
      if guard then
        let keep := (List.range l).filter fun j => !(del.contains j)
        let K := H.restrictPos keep
        rvs := rvs.push { r := r.id, e := w.id
                          del := (del.map fun j => H.evs[j]!.id).mergeSort idLe
                          old := match r.mrf, r.rf with
                            | some .init, _ => .init
                            | some (.w id), _ => .ev id
                            | _, some .bot => .bot
                            | _, some (.snd id) => .ev id
                            | _, _ => .none
                          closed := K.rewiringClosedB r.id }
        if w.isStore then
          let evs := (K.evs.map fun q =>
            if q.id == r.id then { q with mrf := some (.w w.id) } else q).push w
          for wp in none :: K.co.map some do
            let g' : Graph := { evs := evs, co := insertAfter wp w.id K.co }
            if consB V g' then out := out.push g'
        else
          let evs := (K.evs.map fun q =>
            if q.id == r.id then { q with rf := some (.snd w.id) } else q).push w
          let g' : Graph := { evs := evs, co := K.co }
          if consB V g' then out := out.push g'
  return (rvs.toList, out.toList)

/-- All successors of a configuration with the guard-passing revisit candidates; `none` iff
there is no next event. -/
def succs (V : Variant) (k : TieK) (P : Prog) (order : List Tid) (g : Graph) :
    Option (List Graph × List Rv) :=
  match nextX P order g with
  | none => none
  | some e =>
    let keepCons (l : List Graph) := l.filter (consB V)
    some <| match e.act with
    | .load =>
      (keepCons ((MSrc.init :: g.co.map MSrc.w).map fun s =>
        { g with evs := g.evs.push { e with mrf := some s } }), [])
    | .store _ =>
      let nr := keepCons ((none :: g.co.map some).map fun wp =>
        { evs := g.evs.push e, co := insertAfter wp e.id g.co })
      let (rvs, gs) := revisits V k { evs := g.evs.push e, co := g.co ++ [e.id] }
      (nr ++ gs, rvs)
    | .send .. =>
      let H : Graph := { g with evs := g.evs.push e }
      let (rvs, gs) := revisits V k H
      (keepCons [H] ++ gs, rvs)
    | .recvB _ | .recvNB _ =>
      let xs := (g.evs.toList.filter XE.isSend).map (fun s => Src.snd s.id) ++
        (if e.isRecvB then [] else [Src.bot])
      (keepCons (xs.map fun x => { g with evs := g.evs.push { e with rf := some x } }), [])
    | .choose =>
      ([0, 1].map fun v => { g with evs := g.evs.push { e with nd := some v } }, [])
    | _ => ([{ g with evs := g.evs.push e }], [])

/-! ### Depth-first exploration -/

/-- The state of a run. -/
structure St where
  /-- remaining visit budget -/
  fuel : Nat
  visited : Nat := 0
  /-- signatures of the reported graphs, with multiplicity, in report order -/
  reports : Array Sig := #[]
  /-- insertion orders of the reported configurations -/
  orders : Array (List EvId) := #[]
  /-- signatures of the visited configurations -/
  seen : Std.HashSet Sig := {}
  repeated : Nat := 0
  dead : Nat := 0
  exhausted : Bool := false
  /-- guard-passing revisit candidates, over the run -/
  rvs : Array Rv := #[]
  firstRepeat : Option Sig := none
  firstDead : Option Sig := none
  deriving Inhabited

/-- `Visit`, depth-first. The depth argument is the initial fuel: every level costs a visit. -/
def dfs (V : Variant) (k : TieK) (P : Prog) (order : List Tid) : Nat → Graph → St → St
  | 0, _, st => { st with exhausted := true }
  | n + 1, g, st =>
    if st.fuel == 0 then { st with exhausted := true } else
    let s := g.sig
    let rep := st.seen.contains s
    let st := { st with
      fuel := st.fuel - 1
      visited := st.visited + 1
      seen := st.seen.insert s
      repeated := st.repeated + (if rep then 1 else 0)
      firstRepeat := if rep && st.firstRepeat.isNone then some s else st.firstRepeat }
    match succs V k P order g with
    | none => { st with reports := st.reports.push s, orders := st.orders.push g.order }
    | some ([], rvs) =>
      { st with dead := st.dead + 1, rvs := st.rvs ++ rvs.toArray
                firstDead := if st.firstDead.isNone then some s else st.firstDead }
    | some (l, rvs) =>
      l.foldl (fun st g' => dfs V k P order n g' st) { st with rvs := st.rvs ++ rvs.toArray }

/-- Explore `P` under the thread order `order` from the empty configuration. -/
def explore (V : Variant) (k : TieK) (P : Prog) (order : List Tid) (fuel : Nat) : St :=
  dfs V k P order fuel {} { fuel := fuel }

end Mixed
