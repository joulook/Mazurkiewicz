import Mazurkiewicz.Mixed.Proof.Reflect
import Mazurkiewicz.Mixed.Witness

/-!
# Mixed: correspondence with the reference explorer

`toPf` translates a reference graph (`Mixed/Graph.lean`: identity-indexed array, one location,
initial value `0`) into a proof-level graph `Pf.Graph Pred`:

* labels: `load ↦ R(0)`, `store v ↦ W(0,v)`, `send t v ↦ S_asyn(t,v)`, `recvB p ↦ R_⟨asyn,b⟩(p)`,
  `recvNB p ↦ R_⟨asyn,nb⟩(p)`, `choose ↦ ND_{0,1}`, `block`, `error`; `v ∈ p` is `p.mem v`;
* an event is `⟨tid, idx, lab⟩`; its sources are looked up in the array (first entry with that
  translated event) and source identities are resolved with the reference explorer's `find?` (an
  unresolved identity becomes a `block` event that is not in the graph, so the graph is not
  well-formed);
* `co 0` is the reference explorer's `co` resolved likewise, `co x = []` for `x ≠ 0`;
* the initial value `0` is `Program.init` (the initial memory is a field of the program), not part of the graph.

Proved (`wfPfB_iff`, `consPfB_iff`): the Bool tests `wfPfB`, `consPfB` decide `Wf` and
`Model.ConsSC` of the translated graph. They are computed with `#guard` (evaluation, no
`native_decide`) and compared with the reference explorer's `wfB ∧ acyclic porfMasks` and `consB
.ref` on every candidate graph (before the reference explorer's consistency filter) of every
configuration that the reference explorer reaches on the witnesses K1-K12. That comparison is a
check, not a proof.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Corr

open Mixed.Pf (Ev Lab)

instance : Membership Val Pred := ⟨fun p v => p.mem v = true⟩
instance (v : Val) (p : Pred) : Decidable (v ∈ p) := inferInstanceAs (Decidable (p.mem v = true))

/-- The label of a reference action. -/
def lab : Act → Lab Pred
  | .load => .mem (.read 0)
  | .store v => .mem (.write 0 v)
  | .send t v => .msg (.send .asyn t v)
  | .recvB p => .msg (.recv ⟨.asyn, true⟩ p)
  | .recvNB p => .msg (.recv ⟨.asyn, false⟩ p)
  | .choose => .msg (.nd {0, 1})
  | .block => .msg .block
  | .error => .msg .error

/-- The proof-level event of a reference event. -/
def ev (x : XE) : Ev Pred := ⟨x.tid, x.idx, lab x.act⟩

/-- The event with an identity (a `block` event outside the graph if there is none). -/
def evOf (g : Graph) (id : EvId) : Ev Pred :=
  match g.find? id with
  | some x => ev x
  | none => ⟨id.1, id.2, .msg .block⟩

/-- The events, in array order. -/
def evs (g : Graph) : List (Ev Pred) := g.evs.toList.map ev

/-- The reference entry of a proof-level event. -/
def xe? (g : Graph) (e : Ev Pred) : Option XE := g.evs.toList.find? (fun x => decide (ev x = e))

/-- The translation. -/
def toPf (g : Graph) : Pf.Graph Pred where
  events := (evs g).toFinset
  rf := fun e => (xe? g e).bind fun x => x.rf.map fun
    | .bot => .bot
    | .snd id => .snd (evOf g id)
  mrf := fun e => (xe? g e).bind fun x => x.mrf.map fun
    | .init => .init
    | .w id => .w (evOf g id)
  nd := fun e => (xe? g e).bind (·.nd)
  co := fun x => if x = 0 then g.co.map (evOf g) else []

theorem xe?_none {g : Graph} {e : Ev Pred} (he : e ∉ evs g) : xe? g e = none := by
  unfold xe?
  rw [List.find?_eq_none]
  intro x hx hxe
  exact he (List.mem_map.mpr ⟨x, hx, of_decide_eq_true hxe⟩)

theorem pres (g : Graph) : (toPf g).Pres (evs g) [0] where
  events := fun e => List.mem_toFinset
  supp := fun e he => by simp [toPf, xe?_none he]
  co := fun x hx => by
    have : x ≠ 0 := by simpa using hx
    simp [toPf, this]

/-- Well-formedness of the translation, as a test. -/
def wfPfB (g : Graph) : Bool := decide ((toPf g).WfFin (evs g) [0])

/-- SC consistency of the translation, as a test. -/
def consPfB (g : Graph) : Bool :=
  decide ((toPf g).WfFin (evs g) [0] ∧
    Condpor.Targets.acyclicBF (fun a b => decide ((toPf g).HbFin [0] a b)) (evs g) = true)

theorem wfPfB_iff (g : Graph) : wfPfB g = true ↔ (toPf g).Wf := by
  rw [Pf.Graph.wf_iff_fin (pres g)]
  exact decide_eq_true_iff

theorem consPfB_iff (g : Graph) : consPfB g = true ↔ Pf.Model.ConsSC (toPf g) := by
  rw [Pf.Graph.consSC_iff_fin (pres g)]
  exact decide_eq_true_iff

/-! ### The check on the witnesses -/

/-- The thread order. -/
def order (P : Prog) : List Tid := List.range P.codes.size

/-- The revisit successors of the reference explorer before its consistency filter: a copy of
`revisits .ref .least` that also keeps the targets failing the guards and the successors failing
`consB` (`revisits` itself is unchanged). -/
def revisitCands (H : Graph) : List Graph := Id.run do
  let n := H.evs.size
  let l := n - 1
  let w := H.evs[l]!
  let m := Graph.porfMasks .ref H
  let mut out : Array Graph := #[]
  for pr in [0:l] do
    let r := H.evs[pr]!
    let target := if w.isStore then r.isLoad else (r.isRecv && XE.matchesR w r)
    if target && !(Graph.maskHas m pr l) then
      let del := (List.range l).filter fun j => pr < j && !(Graph.maskHas m j l)
      let keep := (List.range l).filter fun j => !(del.contains j)
      let K := H.restrictPos keep
      if w.isStore then
        let evs := (K.evs.map fun q =>
          if q.id == r.id then { q with mrf := some (.w w.id) } else q).push w
        for wp in none :: K.co.map some do
          out := out.push { evs := evs, co := Graph.insertAfter wp w.id K.co }
      else
        let evs := (K.evs.map fun q =>
          if q.id == r.id then { q with rf := some (.snd w.id) } else q).push w
        out := out.push { evs := evs, co := K.co }
  return out.toList

/-- The successors of the reference explorer, before its consistency filter (a copy of `succs`
without `keepCons`, with `revisitCands` for the revisits). -/
def candidates (P : Prog) (g : Graph) : List Graph :=
  match nextX P (order P) g with
  | none => []
  | some e =>
    match e.act with
    | .load =>
      (MSrc.init :: g.co.map MSrc.w).map fun s =>
        { g with evs := g.evs.push { e with mrf := some s } }
    | .store _ =>
      (none :: g.co.map some).map (fun wp =>
        ({ evs := g.evs.push e, co := Graph.insertAfter wp e.id g.co } : Graph)) ++
      revisitCands { evs := g.evs.push e, co := g.co ++ [e.id] }
    | .send .. =>
      [{ g with evs := g.evs.push e }] ++ revisitCands { g with evs := g.evs.push e }
    | .recvB _ | .recvNB _ =>
      let xs := (g.evs.toList.filter XE.isSend).map (fun s => Src.snd s.id) ++
        (if e.isRecvB then [] else [Src.bot])
      xs.map fun x => { g with evs := g.evs.push { e with rf := some x } }
    | .choose => [0, 1].map fun v => { g with evs := g.evs.push { e with nd := some v } }
    | _ => [{ g with evs := g.evs.push e }]

/-- The configurations the reference explorer reaches in at most `n` steps (with repetitions). -/
def reach (P : Prog) : Nat → List Graph → List Graph → List Graph
  | 0, _, acc => acc
  | n + 1, front, acc =>
    let next := front.flatMap fun g => match succs .ref .least P (order P) g with
      | some (gs, _) => gs
      | none => []
    reach P n next (acc ++ next)

/-- The candidate graphs of the configurations the reference explorer reaches on `P`. -/
def allCands (P : Prog) : List Graph :=
  let rs := reach P 12 [{}] [{}]
  rs ++ rs.flatMap (candidates P)

/-- Mutations of a graph, to exercise malformed and inconsistent inputs: every other memory
source of each load, every other message source of each receive, outcome `2` of each choice,
every permutation of `co`, `co` with its head dropped or duplicated. -/
def mutants (g : Graph) : List Graph :=
  let n := g.evs.size
  let ids := g.evs.toList.map XE.id
  let at_ (i : Nat) (f : XE → XE) : Graph := { g with evs := g.evs.set! i (f g.evs[i]!) }
  let perEv := (List.range n).flatMap fun i =>
    let e := g.evs[i]!
    match e.act with
    | .load => (MSrc.init :: ids.map MSrc.w).map fun s => at_ i fun x => { x with mrf := some s }
    | .recvB _ | .recvNB _ =>
      (Src.bot :: ids.map Src.snd).map fun s => at_ i fun x => { x with rf := some s }
    | .choose => [at_ i fun x => { x with nd := some 2 }]
    | _ => [at_ i fun x => { x with mrf := some .init }]
  let coIdx := List.range g.co.length
  let coPerms := (perms coIdx).map fun p => ({ g with co := p.map fun j => g.co[j]! } : Graph)
  let coBad := match g.co with
    | [] => []
    | a :: t => [({ g with co := t } : Graph), ({ g with co := a :: a :: t } : Graph)]
  perEv ++ coPerms ++ coBad

/-- The reference explorer's tests and the reflected tests agree on `g`. -/
def agree (g : Graph) : Bool :=
  (g.consB .ref == consPfB g) && ((g.wfB && Graph.acyclic (g.porfMasks .ref)) == wfPfB g)

open Mixed.Witness in
def witnesses : List Prog := [K1, K2, K3, K4, K5, K6, K7, K8, K9, K10, K11, K12]

/-- Number of candidate graphs, consistent ones, inconsistent ones, disagreements. -/
def stats : Nat × Nat × Nat × Nat :=
  let gs := witnesses.flatMap fun P => (allCands P).flatMap fun g => g :: mutants g
  (gs.length, (gs.filter (·.consB .ref)).length, (gs.filter (!·.consB .ref)).length,
    (gs.filter (!agree ·)).length)

#eval stats

#guard witnesses.all fun P => (allCands P).all fun g => agree g && (mutants g).all agree
-- the population: total, consistent, inconsistent, disagreements
#guard stats = (1349, 543, 806, 0)

/-- Number of graphs on which `wfB ∧ acyclic porfMasks` is false (malformed inputs). -/
def statsWf : Nat :=
  ((witnesses.flatMap fun P => (allCands P).flatMap fun g => g :: mutants g).filter
    fun g => !(g.wfB && Graph.acyclic (g.porfMasks .ref))).length

#eval statsWf
#guard statsWf = 784

/-- The revisit candidates on the reached configurations: total, and rejected by `consB`. -/
def statsRv : Nat × Nat :=
  let gs := witnesses.flatMap fun P => (reach P 12 [{}] [{}]).flatMap fun g =>
    match nextX P (order P) g with
    | some e => match e.act with
      | .store _ => revisitCands { evs := g.evs.push e, co := g.co ++ [e.id] }
      | .send .. => revisitCands { g with evs := g.evs.push e }
      | _ => []
    | none => []
  (gs.length, (gs.filter (!·.consB .ref)).length)

#eval statsRv
#guard statsRv = (12, 1)

/-! ### Widened revisit check

Every thread order of each program (`perms`), the K-witnesses plus five programs with competing
sends, several stores (`co` positions) and non-empty deleted sets. For every revisit candidate
(guard-passing or not, consistent or not) of every configuration reached under that order, the
guard of the reference explorer (`revCond .ref .least`, recomputed here from the reference
explorer's own function) and `consB` are recorded. The counts below are split by the kind of the
revisiting event (store, send), guard pass/fail and `consB` pass/fail, and are over **distinct**
graphs (by the reference explorer's `sig`, so repetitions across orders do not inflate them). They
are observed values pinned as a regression, not hand-derived; the substantive assertions are
agreement on every candidate and its mutants, and non-emptiness of every class. -/

/-- The revisit candidates of `H` with the kind of the revisiting event (`true`: store), the
reference explorer's guard, and the candidate graph (a copy of `revisitCands` that also records the
guard). -/
def revisitCandsG (H : Graph) : List (Bool × Bool × Graph) := Id.run do
  let n := H.evs.size
  let l := n - 1
  let w := H.evs[l]!
  let m := Graph.porfMasks .ref H
  let mut out : Array (Bool × Bool × Graph) := #[]
  for pr in [0:l] do
    let r := H.evs[pr]!
    let target := if w.isStore then r.isLoad else (r.isRecv && XE.matchesR w r)
    if target && !(Graph.maskHas m pr l) then
      let del := (List.range l).filter fun j => pr < j && !(Graph.maskHas m j l)
      let guard := (pr :: del).all (fun x => revCond .ref .least H m x l) &&
        revCond .ref .least H m l l
      let keep := (List.range l).filter fun j => !(del.contains j)
      let K := H.restrictPos keep
      if w.isStore then
        let evs := (K.evs.map fun q =>
          if q.id == r.id then { q with mrf := some (.w w.id) } else q).push w
        for wp in none :: K.co.map some do
          out := out.push (true, guard, { evs := evs, co := Graph.insertAfter wp w.id K.co })
      else
        let evs := (K.evs.map fun q =>
          if q.id == r.id then { q with rf := some (.snd w.id) } else q).push w
        out := out.push (false, guard, { evs := evs, co := K.co })
  return out.toList

/-- The configurations the reference explorer reaches in at most `n` steps under the thread order
`o`. -/
def reachO (P : Prog) (o : List Tid) : Nat → List Graph → List Graph → List Graph
  | 0, _, acc => acc
  | n + 1, front, acc =>
    let next := front.flatMap fun g => match succs .ref .least P o g with
      | some (gs, _) => gs
      | none => []
    reachO P o n next (acc ++ next)

/-- The revisit candidates (kind, guard, graph) of the configurations reached under `o`. -/
def rvCandsO (P : Prog) (o : List Tid) : List (Bool × Bool × Graph) :=
  (reachO P o 12 [{}] [{}]).flatMap fun g =>
    match nextX P o g with
    | some e => match e.act with
      | .store _ => revisitCandsG { evs := g.evs.push e, co := g.co ++ [e.id] }
      | .send .. => revisitCandsG { g with evs := g.evs.push e }
      | _ => []
    | none => []

section
open Code

/-- Additional programs. W1: two competing sends to a blocking receive, and a store that
revisits a load behind it. W2: two stores of T0 and one of T2 (several `co` positions) with two
loads. W3: a store revisiting a load whose deleted set holds a send, a receive and a store.
W4: competing sends to a non-blocking receive followed by a store, and a load. W5: a send that
revisits a receive whose deleted set holds a store and a load. -/
def W1 : Prog := ⟨#[recvB .any (load .done .done) (load .done .done), send 0 0 .done,
  send 0 1 (store 1 .done)]⟩
def W2 : Prog := ⟨#[store 1 (store 0 .done), load (load .done .done) (load .done .done),
  store 1 .done]⟩
def W3 : Prog := ⟨#[load (send 1 0 .done) (send 1 1 .done),
  recvB .any (store 0 .done) (store 0 .done), store 1 .done]⟩
def W4 : Prog := ⟨#[recvNB .any (store 1 .done) (store 0 .done) (store 1 .done),
  send 0 0 .done, send 0 1 (load .done .done)]⟩
def W5 : Prog := ⟨#[recvNB .any (store 1 (load .done .done)) (load .done .done)
  (load .done .done), store 0 .done, send 0 1 .done]⟩

end

open Mixed.Witness in
def progsW : List Prog := witnesses ++ [W1, W2, W3, W4, W5]

/-- All (kind, guard, candidate) triples, over every program and every thread order. -/
def allRv : List (Bool × Bool × Graph) :=
  progsW.flatMap fun P => (perms (List.range P.codes.size)).flatMap (rvCandsO P)

/-- Distinct by (kind, guard, signature). -/
def distinctRv : List (Bool × Bool × Graph) :=
  (allRv.foldl (fun (acc : List (Bool × Bool × Sig) × List (Bool × Bool × Graph)) x =>
    let k := (x.1, x.2.1, x.2.2.sig)
    if acc.1.contains k then acc else (k :: acc.1, x :: acc.2)) ([], [])).2

/-- Counts over distinct candidates: per kind (store, send), (all, guard pass, guard fail,
consB pass, consB fail, guard pass and consB fail). -/
def rvClass (store : Bool) : Nat × Nat × Nat × Nat × Nat × Nat :=
  let l := distinctRv.filter (·.1 == store)
  (l.length, (l.filter (·.2.1)).length, (l.filter (!·.2.1)).length,
    (l.filter (·.2.2.consB .ref)).length, (l.filter (!·.2.2.consB .ref)).length,
    (l.filter fun x => x.2.1 && !x.2.2.consB .ref).length)

/-- Total candidates with repetition, and distinct ones. -/
def rvTotals : Nat × Nat := (allRv.length, distinctRv.length)

#eval rvTotals
#eval rvClass true
#eval rvClass false

-- agreement of the reference explorer's tests with the reflected ones on every distinct candidate
-- and its mutants
#guard distinctRv.all fun x => agree x.2.2 && (mutants x.2.2).all agree
-- every class is populated, for both kinds
#guard [true, false].all fun b =>
  let (n, gp, gf, cp, cf, _) := rvClass b
  n > 0 && gp > 0 && gf > 0 && cp > 0 && cf > 0
-- observed values (regression pins)
#guard rvTotals = (359, 152)
#guard rvClass true = (118, 75, 43, 81, 37, 23)
#guard rvClass false = (34, 18, 16, 31, 3, 0)

end Mixed.Corr
