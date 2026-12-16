import Mazurkiewicz.Mixed.Base

/-!
# Mixed reference explorer: the explorer's graphs (`Graph`)

A graph is an array of events, each with its message source `rf` (receives), its memory source
`mrf` (loads) and its choice `nd`, and the coherence order `co` of the single location `x`.
The explorer's configuration (graph and insertion order) is a graph whose array is in
insertion order; the graph itself does not depend on the array order (`sig` sorts).

Relations: `porfB` = (po ∪ rf ∪ mrf)⁺, `hbB` = (po ∪ rf ∪ mrf ∪ co ∪ fr)⁺, as bit masks of
positions. `consB` = well-formedness (sources exist and match, read-once, co lists exactly the
stores, po-closed identities) and acyclic `hb`. The variant `noMemEdges` drops `mrf` from
`porfB` and `mrf`, `co`, `fr` from `hbB`.
-/

namespace Mixed

/-- The variants of the explorer: the reference and three negative controls. -/
inductive Variant
  | ref
  | noReader
  | noMemEdges
  | badCanon
  deriving DecidableEq, BEq, Repr, Inhabited

def Variant.str : Variant → String
  | .ref => "ref" | .noReader => "noReader" | .noMemEdges => "noMemEdges" | .badCanon => "badCanon"

/-- Memory sources: the initial value or a store. -/
inductive MSrc
  | init
  | w (id : EvId)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- Message sources: `⊥` or a send. -/
inductive Src
  | bot
  | snd (id : EvId)
  deriving DecidableEq, BEq, Repr, Inhabited

/-- An event of the explorer's graph. -/
structure XE where
  tid : Tid
  idx : Nat
  act : Act
  mrf : Option MSrc := none
  rf : Option Src := none
  nd : Option Val := none
  deriving DecidableEq, BEq, Repr, Inhabited

/-- A graph; the array is the insertion order when the graph is a configuration. -/
structure Graph where
  evs : Array XE := #[]
  co : List EvId := []
  deriving BEq, Repr, Inhabited

namespace XE

@[inline] def id (e : XE) : EvId := (e.tid, e.idx)
def isLoad (e : XE) : Bool := match e.act with | .load => true | _ => false
def isStore (e : XE) : Bool := match e.act with | .store _ => true | _ => false
def isSend (e : XE) : Bool := match e.act with | .send .. => true | _ => false
def isRecv (e : XE) : Bool := match e.act with | .recvB _ | .recvNB _ => true | _ => false
def isRecvB (e : XE) : Bool := match e.act with | .recvB _ => true | _ => false

/-- The predicate of a receive. -/
def pred? (e : XE) : Option Pred := match e.act with
  | .recvB p | .recvNB p => some p
  | _ => none

/-- The send `s` matches the receive `r` (the explorer's own test): `s` is a send to `r`'s
thread whose value satisfies `r`'s predicate. -/
def matchesR (s r : XE) : Bool :=
  match s.act, r.pred? with
  | .send d v, some p => d == r.tid && p.mem v
  | _, _ => false

end XE

namespace Graph

/-- The position of the event with identity `id`. -/
def posOf (g : Graph) (id : EvId) : Option Nat := g.evs.findIdx? (fun e => e.id == id)

/-- The event with identity `id`. -/
def find? (g : Graph) (id : EvId) : Option XE := g.evs.find? (fun e => e.id == id)

/-- The value written by a memory source. -/
def mval (g : Graph) : MSrc → Option Val
  | .init => some 0
  | .w id => match g.find? id with
    | some { act := .store v, .. } => some v
    | _ => none

/-- The value a thread sees for an event (its trace entry). -/
def ret (g : Graph) (e : XE) : Option Val :=
  match e.act with
  | .load => match e.mrf with
    | some m => g.mval m
    | none => none
  | .recvB _ | .recvNB _ => match e.rf with
    | some (.snd id) => match g.find? id with
      | some { act := .send _ v, .. } => some v
      | _ => none
    | _ => none
  | .choose => e.nd
  | _ => none

/-- The trace of thread `t` (events in array order; the insertion order contains `po`). -/
def trace (g : Graph) (t : Tid) : List (Option Val) :=
  (g.evs.toList.filter (fun e => e.tid == t)).map g.ret

/-- The number of events of thread `t`. -/
def cnt (g : Graph) (t : Tid) : Nat := g.evs.foldl (fun n e => if e.tid == t then n + 1 else n) 0

/-- A receive of the graph reads the send `id`. -/
def isRead (g : Graph) (id : EvId) : Bool := g.evs.any (fun e => e.rf == some (.snd id))

/-! ### Relations as bit masks over positions -/

/-- Transitive closure of direct-predecessor lists: for each position, the mask of its strict
predecessors. -/
def closure (d : Array (List Nat)) : Array Nat := Id.run do
  let mut m : Array Nat := d.map (fun l => l.foldl (fun a j => a ||| (1 <<< j)) 0)
  for _ in [0:d.size] do
    for i in [0:d.size] do
      let v := d[i]!.foldl (fun a j => a ||| m[j]!) m[i]!
      m := m.set! i v
  return m

/-- The `po`-predecessor of the event at a position (by identity). -/
def poPred (g : Graph) (e : XE) : List Nat :=
  if e.idx == 0 then [] else (g.posOf (e.tid, e.idx - 1)).toList

/-- The position of an event's real message source and memory source (if `mem`). -/
def srcPos (g : Graph) (mem : Bool) (e : XE) : List Nat :=
  let r := match e.rf with
    | some (.snd id) => (g.posOf id).toList
    | _ => []
  let w := if !mem then [] else match e.mrf with
    | some (.w id) => (g.posOf id).toList
    | _ => []
  r ++ w

/-- `porf` masks: (po ∪ rf ∪ mrf)⁺; `noMemEdges` drops `mrf`. -/
def porfMasks (V : Variant) (g : Graph) : Array Nat :=
  closure (g.evs.map fun e => g.poPred e ++ g.srcPos (V != .noMemEdges) e)

/-- `porf a b` for positions. -/
@[inline] def maskHas (m : Array Nat) (a b : Nat) : Bool := (m[b]!).testBit a

/-- The `co`-successor of a memory source (`init`: the first store). -/
def coNext (g : Graph) : MSrc → Option EvId
  | .init => g.co.head?
  | .w id =>
    let rec go : List EvId → Option EvId
      | a :: b :: t => if a == id then some b else go (b :: t)
      | _ => none
    go g.co

/-- `hb` masks: (po ∪ rf ∪ mrf ∪ co ∪ fr)⁺, with `co` by immediate successors and `fr` from a
load to the immediate `co`-successor of its source (the closure adds the rest);
`noMemEdges` drops `mrf`, `co`, `fr`. -/
def hbMasks (V : Variant) (g : Graph) : Array Nat :=
  let mem := V != .noMemEdges
  let n := g.evs.size
  -- direct predecessors from po, rf, mrf
  let d0 : Array (List Nat) := g.evs.map fun e => g.poPred e ++ g.srcPos mem e
  if !mem then closure d0 else
  -- co edges: predecessor of each store in co
  let d1 := Id.run do
    let mut d := d0
    let cps := g.co.filterMap g.posOf
    for (a, b) in cps.zip (cps.drop 1) do
      d := d.modify b (a :: ·)
    -- fr edges: load → co-successor of its source
    for i in [0:n] do
      let e := g.evs[i]!
      match e.mrf with
      | some m => match g.coNext m with
        | some s => match g.posOf s with
          | some j => d := d.modify j (i :: ·)
          | none => pure ()
        | none => pure ()
      | none => pure ()
    return d
  closure d1

/-- Acyclic: no position is its own strict predecessor. -/
def acyclic (m : Array Nat) : Bool := (List.range m.size).all fun i => !(m[i]!.testBit i)

/-! ### Well-formedness and consistency -/

/-- Well-formedness: unique identities, contiguous thread indices, sources and outcomes of the
right kind that exist and match, read-once for sends, `co` lists exactly the stores. -/
def wfB (g : Graph) : Bool := Id.run do
  let n := g.evs.size
  for i in [0:n] do
    let e := g.evs[i]!
    for j in [i+1:n] do
      if g.evs[j]!.id == e.id then return false
    for k in [0:e.idx] do
      if !(g.evs.any (fun e' => e'.tid == e.tid && e'.idx == k)) then return false
    match e.act with
    | .load =>
      if e.rf.isSome || e.nd.isSome then return false
      match e.mrf with
      | some .init => pure ()
      | some (.w id) =>
        match g.find? id with
        | some w => if !w.isStore then return false
        | none => return false
      | none => return false
    | .recvB _ | .recvNB _ =>
      if e.mrf.isSome || e.nd.isSome then return false
      match e.rf with
      | some .bot => if e.isRecvB then return false
      | some (.snd id) =>
        match g.find? id with
        | some s => if !(XE.matchesR s e) then return false
        | none => return false
      | none => return false
    | .choose =>
      if e.mrf.isSome || e.rf.isSome then return false
      match e.nd with
      | some v => if !(v == 0 || v == 1) then return false
      | none => return false
    | _ => if e.mrf.isSome || e.rf.isSome || e.nd.isSome then return false
    -- read-once
    match e.rf with
    | some (.snd id) =>
      for j in [i+1:n] do
        if g.evs[j]!.rf == some (.snd id) then return false
    | _ => pure ()
  -- co: exactly the stores, without repetition
  let stores := g.evs.toList.filter XE.isStore
  if g.co.length != stores.length then return false
  if !(stores.all fun s => g.co.contains s.id) then return false
  if g.co.eraseDups.length != g.co.length then return false
  return true

/-- Consistency: well-formed and `hb` acyclic (SC with asynchronous messages, no exclusive accesses). -/
def consB (V : Variant) (g : Graph) : Bool := g.wfB && acyclic (g.hbMasks V)

/-- The `co`-predecessor of a store, as a signature source. -/
def coPred (g : Graph) (id : EvId) : SigSrc :=
  let rec go (prev : SigSrc) : List EvId → SigSrc
    | [] => .none
    | a :: t => if a == id then prev else go (.ev a) t
  go .init g.co

/-- The signature of a graph (sorted, insertion order forgotten). -/
def sig (g : Graph) : Sig :=
  Sig.ofList <| g.evs.toList.map fun e =>
    let s : SigSrc := match e.act with
      | .load => match e.mrf with
        | some .init => .init
        | some (.w id) => .ev id
        | none => .none
      | .recvB _ | .recvNB _ => match e.rf with
        | some .bot => .bot
        | some (.snd id) => .ev id
        | none => .none
      | .store _ => g.coPred e.id
      | .choose => match e.nd with
        | some v => .val v
        | none => .none
      | _ => .none
    (e.id, e.act, s)

/-- The insertion order (identities in array order). -/
def order (g : Graph) : List EvId := g.evs.toList.map XE.id

end Graph

end Mixed
