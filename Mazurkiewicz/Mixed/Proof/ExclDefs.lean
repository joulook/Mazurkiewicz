import Mazurkiewicz.Mixed.Proof.GetNext

/-!
# Mixed with exclusive accesses: definitions

The definitions of `Condpor/Rmw/Defs.lean` and `Condpor/Rmw/Ext.lean` over mixed graphs, and the
search of `Alg.lean` with the mate rule.

* `XProg Q`: a mixed program with a table of exclusive accesses (`Condpor.XProgram`): only
  memory reads and writes are exclusive, and an exclusive write comes directly after an
  exclusive read of the same location by the same thread.
* `XProg.IsEx`, `XProg.RMW` (a completed pair), `XProg.Mate` (a prospective pair: an exclusive
  read, the last event of its thread, whose next event is an exclusive write),
  `XProg.Pending`, `Graph.ImmCo`, `XProg.Atomic`: as `Condpor.XProgram.IsEx`, `RMW`, `Mate`,
  `Pending`, `Condpor.Graph.ImmCo`, `Condpor.XProgram.Atomic`, with the memory source `mrf` in
  place of Trust's `rf` and `IsWriteOf x` in place of `loc`.
* `ModelX Q`: the model interface of `Model.lean` without `ext_write`. A model with atomicity
  cannot place every write `co`-last (an exclusive write must follow the source of its read),
  so the write clauses are the program-dependent `ExtensibleE` (a non-exclusive write placed
  `co`-last; an exclusive write placed `co`-last when its read reads `maxWrite`) and
  `ExclExtensibleE` (an exclusive write whose read's source is not taken by a completed pair
  has a consistent place), as `Condpor.ExtensibleX` and `Condpor.ExclExtensible`.
  `Model.toX` forgets `ext_write`.
* `ModelX.Usable`, `availM`, `nextP`, `FullM`: the definitions of `Model.lean` for `ModelX`
  (`Model.toX_nextP`: they agree with those of the model).
* `nextE` (the scheduler with the mate rule): the write of the first prospective pair in thread
  order, if there is one; otherwise `nextP`, the first usable event in thread order.
* `NrAddE`, `StepE`, `ReachE`, `StepSeqE`: `NrAdd`, `StepX`, `ReachX`, `StepSeq` with `nextE` in
  place of `nextP` and `ModelX` in place of `Model`. The revisit condition `RevCond`, the guards
  `RevGuard`, `ValidPos`, `revisitCfgS` and `revisitCfgW` are used unchanged: an exclusive write
  revisits and is revisited under the same conditions as a plain write (as in
  `Condpor/Alg.lean`, whose `IsMaximallyAdded` has no clause for exclusive events); atomicity
  enters through the consistency check of every successor.
* `TieQ9E`, `Config.InvE`, `ModelX.SemE`: `TieQ9`, `Config.Inv`, `Model.Sem` for `ModelX`.
* `consSCX P G := Model.ConsSC G ∧ P.Atomic G`: SC with asynchronous messages and atomicity.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation

variable {Q : Type} [DecidableEq Q] [Membership Val Q]

/-! ### Programs with exclusive accesses -/

/-- A mixed program with exclusive accesses (`Condpor.XProgram`). -/
structure XProg (Q : Type) extends Program Q where
  /-- the action of thread `t` after the trace `u` is exclusive -/
  ex : Tid → List (Option Val) → Bool
  /-- only memory reads and writes are exclusive -/
  ex_rw : ∀ t u, ex t u = true → ∃ a, step t u = some (.mem a)
  /-- an exclusive write comes directly after an exclusive read of the same location by the same
  thread -/
  ex_write : ∀ t u x v, ex t u = true → step t u = some (.mem (.write x v)) →
    ∃ u₀ a, u = u₀ ++ [some a] ∧ ex t u₀ = true ∧ step t u₀ = some (.mem (.read x))

namespace XProg

variable (P : XProg Q)

/-- The event `e` of `G` is exclusive (`Condpor.XProgram.IsEx`). -/
def IsEx (G : Graph Q) (e : Ev Q) : Prop :=
  P.ex e.tid (G.traceBefore P.init e.tid e.idx) = true

/-- A completed pair of `G` (`Condpor.XProgram.RMW`). -/
def RMW (G : Graph Q) (r w : Ev Q) : Prop :=
  r ∈ G.events ∧ w ∈ G.events ∧ w.tid = r.tid ∧ w.idx = r.idx + 1 ∧ r.IsRead ∧ w.IsWrite ∧
    P.IsEx G r ∧ P.IsEx G w

/-- A prospective pair (`Condpor.XProgram.Mate`): `r` is an exclusive read of `G`, the last event
of its thread, and the next event `w` of that thread is an exclusive write. -/
def Mate (G : Graph Q) (r w : Ev Q) : Prop :=
  r ∈ G.events ∧ r.IsRead ∧ P.IsEx G r ∧ r.tid ∈ P.threads ∧ P.nextEv G r.tid = some w ∧
    w.idx = r.idx + 1 ∧ w.IsWrite ∧ P.ex w.tid (G.trace P.init w.tid) = true

/-- `r` is a pending exclusive read of `G` (`Condpor.XProgram.Pending`). -/
def Pending (G : Graph Q) (r : Ev Q) : Prop := ∃ w, P.Mate G r w

end XProg

/-- `w` is the immediate successor of `s` in the coherence order of `x`
(`Condpor.Graph.ImmCo`; `init` is implicitly first). -/
def Graph.ImmCo (G : Graph Q) (x : Loc) : MSrc Q → Ev Q → Prop
  | .init, w => ∃ l, G.co x = w :: l
  | .w p, w => ∃ l₁ l₂, G.co x = l₁ ++ p :: w :: l₂

/-- Atomicity (`Condpor.XProgram.Atomic`): the write of every completed pair is the immediate
coherence successor of the memory source of its read. Pending reads are not constrained. -/
def XProg.Atomic (P : XProg Q) (G : Graph Q) : Prop :=
  ∀ r w, P.RMW G r w → ∀ s, G.mrf r = some s → ∀ x, w.IsWriteOf x → G.ImmCo x s w

/-- A model is a `ModelX` (forget `ext_write`). -/
abbrev Model.toX (M : Model Q) : ModelX Q := M.toModelX

/-- The write clauses with exclusive writes (`Condpor.ExtensibleX`, its clauses `ext_write` and
`ext_wex`; the other clauses are fields of `ModelX`). -/
structure ExtensibleE (P : XProg Q) (M : ModelX Q) : Prop where
  /-- a next write that is not exclusive, placed `co`-last -/
  ext_write : ∀ G (e : Ev Q) x, G.Wf → P.Exec G → M.cons G → P.nextEv G e.tid = some e →
    e.IsWriteOf x → P.ex e.tid (G.trace P.init e.tid) = false → M.cons (G.add e none none none)
  /-- the write of a prospective pair whose read reads the `co`-last write, placed `co`-last -/
  ext_wex : ∀ G (r e : Ev Q) x, G.Wf → P.Exec G → M.cons G → P.Mate G r e → e.IsWriteOf x →
    G.mrf r = some (G.maxWrite x) → M.cons (G.add e none none none)

/-- Exclusive-write extensibility (`Condpor.ExclExtensible`): if the source of the read of a
prospective pair is not the source of the read of a completed pair, the write has a consistent
place. -/
def ExclExtensibleE (P : XProg Q) (M : ModelX Q) : Prop :=
  ∀ G (r e : Ev Q) x (s : MSrc Q), G.Wf → P.Exec G → M.cons G → P.Mate G r e → e.IsWriteOf x →
    G.mrf r = some s → (¬ ∃ r' w', P.RMW G r' w' ∧ G.mrf r' = some s) →
    ∃ wp, ValidPos G x wp ∧ M.cons (G.addAt e wp)

/-! ### Availability and the scheduler with the mate rule -/

theorem Model.toX_availM (M : Model Q) (P : Program Q) (G : Graph Q) :
    M.toX.availM P G = M.availM P G := rfl

theorem Model.toX_nextP (M : Model Q) (P : Program Q) (G : Graph Q) :
    M.toX.nextP P G = M.nextP P G := rfl

/-- The writes of the prospective pairs of `G`, in thread order. -/
noncomputable def XProg.mates (P : XProg Q) (G : Graph Q) : List (Ev Q) :=
  P.threads.filterMap fun t =>
    (P.nextEv G t).filter (fun w => @decide (∃ r, P.Mate G r w) (Classical.propDecidable _))

/-- **The scheduler with the mate rule**: the write of the first prospective pair in thread
order, if there is one; otherwise the first usable event in thread order. -/
noncomputable def ModelX.nextE (M : ModelX Q) (P : XProg Q) (G : Graph Q) : Option (Ev Q) :=
  (P.mates G).head?.or (M.nextP P.toProgram G)

/-! ### The search with exclusive accesses -/

/-- `NrAdd` with the scheduler `nextE`. -/
def NrAddE (M : ModelX Q) (P : XProg Q) (G : Graph Q) (e : Ev Q) (src : Option (Src Q))
    (msrc : Option (MSrc Q)) (out : Option Val) : Prop :=
  M.nextE P G = some e ∧
    ((∃ v, e.IsND ∧ v ∈ e.ndSet ∧ src = none ∧ msrc = none ∧ out = some v) ∨
     (e.IsRecv ∧ msrc = none ∧ out = none ∧ (src = some .bot ∨ ∃ s ∈ G.S, src = some (.snd s)) ∧
        M.cons (G.add e src msrc out)) ∨
     (∃ x, e.IsReadOf x ∧ src = none ∧ out = none ∧
        (msrc = some .init ∨ ∃ w ∈ G.co x, msrc = some (.w w)) ∧ M.cons (G.add e src msrc out)) ∨
     (e.IsSend ∧ src = none ∧ msrc = none ∧ out = none ∧ M.cons (G.add e src msrc out)) ∨
     (e.IsLoc ∧ src = none ∧ msrc = none ∧ out = none))

/-- The step of the search with exclusive accesses: `StepX` with the scheduler `nextE`. -/
inductive StepE (M : ModelX Q) (tie : Tie Q) (P : XProg Q) : Config Q → Config Q → Prop
  /-- a non-revisit step of a non-write -/
  | nr {c : Config Q} {e : Ev Q} {src msrc out} :
      NrAddE M P c.G e src msrc out → StepE M tie P c (c.add e src msrc out)
  /-- a non-revisit step of a write, at a valid `co` position -/
  | nrW {c : Config Q} {e : Ev Q} {x : Loc} {wp : MSrc Q} :
      M.nextE P c.G = some e → e.IsWriteOf x → ValidPos c.G x wp → M.cons (c.G.addAt e wp) →
      StepE M tie P c (c.addAt e wp)
  /-- a revisit by a send -/
  | revS {c : Config Q} {e r : Ev Q} :
      M.nextE P c.G = some e → e.IsSend → RevGuard tie (c.add e none none none) r e →
      M.cons ((c.add e none none none).revisitCfgS r e).G →
      StepE M tie P c ((c.add e none none none).revisitCfgS r e)
  /-- a revisit by a write (exclusive or not), placed `co`-last in the guard graph, then at `wp`
  of the kept graph -/
  | revW {c : Config Q} {e r : Ev Q} {x : Loc} {wp : MSrc Q} :
      M.nextE P c.G = some e → e.IsWriteOf x → RevGuard tie (c.add e none none none) r e →
      ValidPos ((c.add e none none none).G.remove
        (insert e ((c.add e none none none).del r e))) x wp →
      M.cons ((c.add e none none none).revisitCfgW r e wp).G →
      StepE M tie P c ((c.add e none none none).revisitCfgW r e wp)

/-- Reachability from the empty configuration. -/
def ReachE (M : ModelX Q) (tie : Tie Q) (P : XProg Q) (c : Config Q) : Prop :=
  ReflTransGen (StepE M tie P) Config.init c

/-- A sequence of steps (`StepSeq` for `StepE`). -/
inductive StepSeqE (M : ModelX Q) (tie : Tie Q) (P : XProg Q) :
    Config Q → List (Config Q) → Config Q → Prop
  | nil (c : Config Q) : StepSeqE M tie P c [] c
  | cons {c d c' : Config Q} {S : List (Config Q)} :
      StepE M tie P c d → StepSeqE M tie P d S c' → StepSeqE M tie P c (d :: S) c'

/-- SC with asynchronous messages and atomicity. -/
def consSCX (P : XProg Q) (G : Graph Q) : Prop := Model.ConsSC G ∧ P.Atomic G

/-! ### Canonical replay of pairs

`ReplayLastSrc tie P G l`: along the canonical replay of `l` from `G`, whenever the next listed
event is the write of a prospective pair, the read of the pair reads the `co`-last write of its
location (the premise of the write clause `ext_wex`). -/

/-- The last-source condition along a canonical replay. -/
def ReplayLastSrc (tie : Tie Q) (P : XProg Q) (G : Graph Q) (l : List (Ev Q)) : Prop :=
  ∀ l₁ m l₂ Z, l = l₁ ++ m :: l₂ → Replay tie P.toProgram G l₁ Z →
    ∀ q x, P.Mate Z q m → m.IsWriteOf x → Z.mrf q = some (Z.maxWrite x)

end Mixed.Pf
