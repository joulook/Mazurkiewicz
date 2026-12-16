/-!
# Mixed reference explorer: passive types and syntax interpretation (`Base`)

This module is the only code shared by the explorer (`Graph`, `Explore`) and the operational
oracle (`Oracle`). It holds types, the program syntax `Code`, its interpretation `Code.step`
(the next action after a trace of returned values), predicate membership, the generator `gen`,
signatures `Sig` and printing. It contains no relation on events, no enabledness test, no
source selection, no consistency, no deletion and no scheduling.

Representation choice: the branches of `recvB p` and `recvNB p` for the
values `0` and `1` are two fields `k0 k1`; a branch that `p` excludes is not a branch and is
always `done` (the generator produces nothing else there, `Code.step` never takes it, and it
counts zero in `size` and `depth`). This keeps `Code` a plain inductive type.
-/

namespace Mixed

/-- Thread identifiers: positions in the program. -/
abbrev Tid := Nat
/-- Values; the generator uses `0` and `1` only. -/
abbrev Val := Nat
/-- Event identity `(thread, index in the thread)`. -/
abbrev EvId := Tid × Nat

/-- Receive predicates: every value, or exactly one value. -/
inductive Pred
  | any
  | only (v : Val)
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

/-- Predicate membership. -/
def Pred.mem : Pred → Val → Bool
  | .any, _ => true
  | .only u, v => u == v

/-- The order index of a predicate in its domain `[any, only 0, only 1]`. -/
def Pred.rank : Pred → Nat
  | .any => 0
  | .only v => v + 1

/-- Actions (labels without sources). -/
inductive Act
  | load
  | store (v : Val)
  | send (t : Tid) (v : Val)
  | recvB (p : Pred)
  | recvNB (p : Pred)
  | choose
  | block
  | error
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

/-- Thread code. `recvB p k0 k1`: after value `v` continue with `kv` (only if `p.mem v`);
`recvNB p kb k0 k1`: after `⊥` continue with `kb`. `load`, `choose`: one branch per value. -/
inductive Code
  | done
  | block
  | error
  | store (v : Val) (k : Code)
  | send (t : Tid) (v : Val) (k : Code)
  | load (k0 k1 : Code)
  | recvB (p : Pred) (k0 k1 : Code)
  | recvNB (p : Pred) (kb k0 k1 : Code)
  | choose (k0 k1 : Code)
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

namespace Code

/-- The branch for value `v` (`none` outside `{0, 1}`). -/
def pick (k0 k1 : Code) (v : Val) : Option Code :=
  if v == 0 then some k0 else if v == 1 then some k1 else none

/-- `Code.step k tr`: the next action of a thread with code `k` after the trace `tr` of
returned values (one entry per performed action: the value read, received or chosen, `none`
for `⊥` and for actions returning nothing). `none`: the thread has no next action. -/
def step : Code → List (Option Val) → Option Act
  | .done, _ => none
  | .block, [] => some .block
  | .block, _ :: _ => none
  | .error, [] => some .error
  | .error, _ :: _ => none
  | .store v _, [] => some (.store v)
  | .store _ k, _ :: tr => k.step tr
  | .send t v _, [] => some (.send t v)
  | .send _ _ k, _ :: tr => k.step tr
  | .load _ _, [] => some .load
  | .load k0 k1, some v :: tr => match pick k0 k1 v with
    | some k => k.step tr
    | none => none
  | .load _ _, none :: _ => none
  | .recvB p _ _, [] => some (.recvB p)
  | .recvB p k0 k1, some v :: tr =>
    if p.mem v then match pick k0 k1 v with
      | some k => k.step tr
      | none => none
    else none
  | .recvB _ _ _, none :: _ => none
  | .recvNB p _ _ _, [] => some (.recvNB p)
  | .recvNB _ kb _ _, none :: tr => kb.step tr
  | .recvNB p _ k0 k1, some v :: tr =>
    if p.mem v then match pick k0 k1 v with
      | some k => k.step tr
      | none => none
    else none
  | .choose _ _, [] => some .choose
  | .choose k0 k1, some v :: tr => match pick k0 k1 v with
    | some k => k.step tr
    | none => none
  | .choose _ _, none :: _ => none

/-- The action subterms of a code, with repetitions (`done` is not an action). -/
def subterms : Code → List Code
  | .done => []
  | c@(.block) => [c]
  | c@(.error) => [c]
  | c@(.store _ k) => c :: k.subterms
  | c@(.send _ _ k) => c :: k.subterms
  | c@(.load k0 k1) => c :: (k0.subterms ++ k1.subterms)
  | c@(.recvB _ k0 k1) => c :: (k0.subterms ++ k1.subterms)
  | c@(.recvNB _ kb k0 k1) => c :: (kb.subterms ++ k0.subterms ++ k1.subterms)
  | c@(.choose k0 k1) => c :: (k0.subterms ++ k1.subterms)

/-- `size k`: the number of distinct action subterms; structurally equal subterms of one thread count once. -/
def size (k : Code) : Nat := k.subterms.eraseDups.length

/-- `depth k`: the most action nodes on a root-to-leaf path. -/
def depth : Code → Nat
  | .done => 0
  | .block | .error => 1
  | .store _ k | .send _ _ k => k.depth + 1
  | .load k0 k1 | .recvB _ k0 k1 | .choose k0 k1 => max k0.depth k1.depth + 1
  | .recvNB _ kb k0 k1 => max kb.depth (max k0.depth k1.depth) + 1

/-- The constructor order: the order of the constructors of `Code`. -/
def ctorRank : Code → Nat
  | .done => 0 | .block => 1 | .error => 2 | .store .. => 3 | .send .. => 4 | .load .. => 5
  | .recvB .. => 6 | .recvNB .. => 7 | .choose .. => 8

/-- The scalar fields, left to right, as ranks in their domain order. -/
def scalars : Code → List Nat
  | .store v _ => [v]
  | .send t v _ => [t, v]
  | .recvB p _ _ | .recvNB p _ _ _ => [p.rank]
  | _ => []

/-- The children, left to right (branches in the order `⊥, 0, 1`). -/
def children : Code → List Code
  | .store _ k | .send _ _ k => [k]
  | .load k0 k1 | .recvB _ k0 k1 | .choose k0 k1 => [k0, k1]
  | .recvNB _ kb k0 k1 => [kb, k0, k1]
  | _ => []

/-- Lexicographic comparison of lists of naturals. -/
def cmpNats : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ => .lt
  | _, [] => .gt
  | a :: l, b :: l' => (compare a b).then (cmpNats l l')

/-- The total order on codes: size, constructor, scalars, children left to right. -/
def cmp : Code → Code → Ordering
  | a, b =>
    (compare a.size b.size).then <|
    (compare a.ctorRank b.ctorRank).then <|
    (cmpNats a.scalars b.scalars).then <|
    cmpChildren a b
where
  /-- Children of two codes with the same constructor, left to right. -/
  cmpChildren : Code → Code → Ordering
  | .store _ k, .store _ k' | .send _ _ k, .send _ _ k' => cmp k k'
  | .load k0 k1, .load k0' k1' | .recvB _ k0 k1, .recvB _ k0' k1'
  | .choose k0 k1, .choose k0' k1' => (cmp k0 k0').then (cmp k1 k1')
  | .recvNB _ kb k0 k1, .recvNB _ kb' k0' k1' =>
    (cmp kb kb').then ((cmp k0 k0').then (cmp k1 k1'))
  | _, _ => .eq

/-! ### Printing -/

def Pred.str : Pred → String
  | .any => "*"
  | .only v => toString v

/-- Code in the signature notation; `; done` is omitted. -/
def str : Code → String
  | .done => "done"
  | .block => "block"
  | .error => "error"
  | .store v k => s!"store {v}" ++ tail k
  | .send t v k => s!"send({t},{v})" ++ tail k
  | .load k0 k1 => s!"load\{0:{k0.str}, 1:{k1.str}}"
  | .recvB p k0 k1 => s!"recvB({Pred.str p})\{" ++ brs p k0.str k1.str ++ "}"
  | .recvNB p kb k0 k1 => s!"recvNB({Pred.str p})\{⊥:{kb.str}, " ++ brs p k0.str k1.str ++ "}"
  | .choose k0 k1 => s!"choose\{0:{k0.str}, 1:{k1.str}}"
where
  tail (k : Code) : String := match k with
    | .done => ""
    | k => "; " ++ k.str
  brs (p : Pred) (s0 s1 : String) : String :=
    String.intercalate ", " ((if p.mem 0 then ["0:" ++ s0] else []) ++
      (if p.mem 1 then ["1:" ++ s1] else []))

end Code

/-! ### Programs and the generator -/

/-- A program: one code per thread; thread id = position. -/
structure Prog where
  codes : Array Code
  deriving Inhabited

def Prog.str (P : Prog) : String :=
  String.intercalate " ‖ " ((List.range P.codes.size).map fun t =>
    s!"T{t}: {(P.codes.getD t .done).str}")

/-- The values of the payload domain, in order. -/
def vals : List Val := [0, 1]
/-- The predicates, in domain order. -/
def preds : List Pred := [.any, .only 0, .only 1]

/-- A generated code with its distinct action subterms (its size is their number). -/
abbrev Entry := Code × List Code

/-- Union of two lists without repetition. -/
def union (a b : List Code) : List Code := a ++ b.filter (fun c => !a.contains c)

/-- One level of the generator: all codes whose children are in `sub` (sorted by size), plus
the leaves, with size `≤ n`, for `nt` threads. The new root is never among the subterms of its
children, so its subterm list is the root followed by the union of the children's. -/
def genLevel (nt n : Nat) (sub : Array Entry) : Array Entry := Id.run do
  let mut out : Array Entry := #[(.done, []), (.block, [.block]), (.error, [.error])]
  let mk (c : Code) (u : List Code) : Entry := (c, c :: u)
  for (k, sk) in sub do
    if sk.length + 1 > n then break
    for v in vals do
      out := out.push (mk (.store v k) sk)
    for t in List.range nt do
      for v in vals do
        out := out.push (mk (.send t v k) sk)
    out := out.push (mk (.recvB (.only 0) k .done) sk)
    out := out.push (mk (.recvB (.only 1) .done k) sk)
  for (a, sa) in sub do
    if sa.length + 1 > n then break
    for (b, sb) in sub do
      if sb.length + 1 > n then break
      let u := union sa sb
      if u.length + 1 > n then continue
      out := out.push (mk (.load a b) u)
      out := out.push (mk (.recvB .any a b) u)
      out := out.push (mk (.choose a b) u)
      -- `recvNB (only v) kb kv`: `a` is the `⊥` branch, `b` the branch of `v`
      out := out.push (mk (.recvNB (.only 0) a b .done) u)
      out := out.push (mk (.recvNB (.only 1) a .done b) u)
      for (kb, sbb) in sub do
        if sbb.length + 1 > n then break
        let u2 := union sbb u
        if u2.length + 1 > n then continue
        out := out.push (mk (.recvNB .any kb a b) u2)
  return out

/-- All codes of depth `≤ d` and size `≤ n` for `nt` threads, sorted by size (not yet by
`Code.cmp`), without repetition (each level contains the previous one). -/
def genCodes (nt n : Nat) : Nat → Array Entry
  | 0 => #[(.done, [])]
  | d + 1 =>
    let l := genLevel nt n (genCodes nt n d)
    (l.toList.mergeSort (fun a b => a.2.length ≤ b.2.length)).toArray

/-- The code table for programs with `nt` threads: all codes of depth `≤ L`, size `≤ N`,
sorted by `Code.cmp` (size first), with their sizes. -/
def codeTable (nt L N : Nat) : Array (Code × Nat) :=
  let l := (genCodes nt N L).toList.map (fun e => (e.1, e.2.length))
  (l.mergeSort (fun a b => a.2 < b.2 || (a.2 == b.2 && Code.cmp a.1 b.1 != .gt))).toArray

/-- Iterate over the programs with `nt` threads (in lexicographic order of the sorted table),
total size `≤ N`, calling `f` with each; `f` returns `false` to stop. -/
partial def forProgsN (tab : Array (Code × Nat)) (nt N : Nat) (f : Prog → IO Bool) : IO Bool :=
  let rec go (i budget : Nat) (pre : Array Code) : IO Bool := do
    if i == nt then return (← f ⟨pre⟩)
    for (c, s) in tab do
      if s > budget then break
      if !(← go (i + 1) (budget - s) (pre.push c)) then return false
    return true
  go 0 N #[]

/-- `gen T L N cap`: iterate over all programs with `1..T` threads, each code of depth `≤ L` and
size `≤ cap` (a per-thread size bound; default `N`), total size `≤ N`, ordered by thread count, then lexicographically in the thread codes.
The tables are sorted by size first, so a table scan stops at the first code over budget. -/
def forGen (T L N : Nat) (cap : Nat := N) (f : Prog → IO Bool) : IO Bool := do
  for nt in List.range' 1 T do
    let tab := (codeTable nt L N).filter (·.2 ≤ cap)
    if !(← forProgsN tab nt N f) then return false
  return true

/-- `gen T L N` as a list (for small bounds and tests). -/
def gen (T L N : Nat) (cap : Nat := N) : List Prog :=
  (List.range' 1 T).flatMap fun nt =>
    let tab := (codeTable nt L N).toList.filter (·.2 ≤ cap)
    let rec prods : Nat → Nat → List (List Code)
      | 0, _ => [[]]
      | k + 1, b => tab.flatMap fun (c, s) =>
          if s ≤ b then (prods k (b - s)).map (c :: ·) else []
    (prods nt N).map fun cs => ⟨cs.toArray⟩

/-- Insert `a` at every position. -/
def insAll (a : Nat) : List Nat → List (List Nat)
  | [] => [[a]]
  | b :: l => (a :: b :: l) :: (insAll a l).map (b :: ·)

/-- All permutations of a list (thread orders). -/
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | a :: l => (perms l).flatMap (insAll a)

/-! ### Signatures -/

/-- The source part of a signature entry: a load's `init` or writer, a receive's `⊥` or send,
a store's coherence predecessor (`init` or a store), a choice's value, or nothing. -/
inductive SigSrc
  | init
  | bot
  | ev (id : EvId)
  | val (v : Val)
  | none
  deriving DecidableEq, BEq, Hashable, Repr, Inhabited

/-- A signature entry. -/
abbrev SigEv := EvId × Act × SigSrc

/-- A signature: entries sorted by identity. -/
abbrev Sig := List SigEv

/-- Lexicographic order on identities. -/
def idLe (a b : EvId) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-- Sort entries into a signature. -/
def Sig.ofList (l : List SigEv) : Sig := l.mergeSort (fun a b => idLe a.1 b.1)

def SigSrc.str : SigSrc → String
  | .init => "init"
  | .bot => "bot"
  | .ev (t, i) => s!"{t}.{i}"
  | .val v => toString v
  | .none => ""

/-- An entry in the signature notation: `L[src]`, `R[src]`, `Wv[co-pred]`, `S`, `Cv`, `B`, `E`. -/
def SigEv.str : SigEv → String
  | ((t, i), a, s) =>
    let id := s!"{t}.{i}"
    match a with
    | .load => s!"{id} L[{s.str}]"
    | .store v => s!"{id} W{v}[{s.str}]"
    | .send d v => s!"{id} S({d},{v})"
    | .recvB _ | .recvNB _ => s!"{id} R[{s.str}]"
    | .choose => s!"{id} C{s.str}"
    | .block => s!"{id} B"
    | .error => s!"{id} E"

def Sig.str (s : Sig) : String := "{" ++ String.intercalate ", " (s.map SigEv.str) ++ "}"

end Mixed
