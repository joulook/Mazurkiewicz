import Mazurkiewicz.Mixed.Proof.MixDefs

/-!
# Mailbox messages: definitions

Must's mailbox condition in the mixed setting: some strict total order `L` on **all** mailbox
sends of the graph (one order, not one per destination) contains `hb = (po ∪ rf ∪ mrf ∪ co ∪ fr)⁺`
between them, and conditions (b), (c) hold for `[S^mbox]; L; [S^mbox]`. On a graph without memory
events `hb` is Must's `porf`.

* `Graph.Mbox`, `Graph.ConsAll := ConsSC ∧ P2P ∧ CD ∧ Mbox` (all four models: `asyn` unordered,
  `p2p` FIFO per sender and destination, `cd` causally ordered, `mbox` one order for all
  mailboxes containing `hb`), `consAllX P` with atomicity.
* `Graph.Forced s s'`: the order must put the mailbox send `s` before the mailbox send `s'`: a
  receive `r` read `s`, `s'` goes to the same destination, `r` accepts the value of `s'`, and `s'`
  is not read by a receive `po`-before `r`. On a well-formed graph, `Mbox` holds iff
  `hb ∪ Forced` is acyclic on the mailbox sends.
* Executable: `hbL` (`hb` over a list of the events), `mboxL` (the acyclicity test over a list),
  `mboxB` (on a graph), `consAllB`, `consAllXB`; the explorers `exploreAllC` and `exploreAllEC`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation

namespace Graph

variable {Q : Type} [DecidableEq Q] [Membership Val Q] (G : Graph Q)

/-- `a` is a mailbox send of `G`. -/
def MboxSend (a : Ev Q) : Prop := a ∈ G.events ∧ a.SendOf .mbox

/-- `L` is a strict total order on the mailbox sends of `G` containing `hb` between them. -/
structure MboxOrd (L : Ev Q → Ev Q → Prop) : Prop where
  /-- irreflexive -/
  irrefl : ∀ a, G.MboxSend a → ¬ L a a
  /-- transitive -/
  trans : ∀ a b c, G.MboxSend a → G.MboxSend b → G.MboxSend c → L a b → L b c → L a c
  /-- total -/
  total : ∀ a b, G.MboxSend a → G.MboxSend b → a ≠ b → L a b ∨ L b a
  /-- contains `hb` -/
  hb : ∀ a b, G.MboxSend a → G.MboxSend b → G.hb a b → L a b

/-- `[S^mbox]; L; [S^mbox]`. -/
def soMbox (L : Ev Q → Ev Q → Prop) (a b : Ev Q) : Prop :=
  a.SendOf .mbox ∧ b.SendOf .mbox ∧ L a b

/-- The mailbox condition: some order satisfies (b), (c). -/
def Mbox : Prop := ∃ L, G.MboxOrd L ∧ G.CondB (soMbox L) ∧ G.CondC (soMbox L)

/-- **SC with all four models**: `asyn` unordered, `p2p` FIFO per sender and destination, `cd`
causally ordered, `mbox` one order for all mailboxes containing `hb`. -/
def ConsAll : Prop := Model.ConsSC G ∧ G.P2P ∧ G.CD ∧ G.Mbox

/-- The order must put the mailbox send `s` before the mailbox send `s'`. -/
def Forced (s s' : Ev Q) : Prop :=
  s.SendOf .mbox ∧ s'.SendOf .mbox ∧ s' ∈ G.events ∧ s' ≠ s ∧ s'.dst? = s.dst? ∧
    ∃ r ∈ G.events, G.rf r = some (.snd s) ∧ s'.ValMatches r ∧
      ¬ ∃ q ∈ G.events, G.rf q = some (.snd s') ∧ G.po q r

variable [∀ (v : Val) (q : Q), Decidable (v ∈ q)]

instance (s s' : Ev Q) : Decidable (G.Forced s s') := by
  unfold Forced
  infer_instance

/-- `hb` over the list `L` of the events. -/
def hbL (L : List (Ev Q)) (a b : Ev Q) : Bool :=
  Condpor.Targets.reachNF (fun x y => decide (G.HbFin (wLocs L) x y)) L L.length a b

/-- The mailbox test over the list `L`: `hb ∪ Forced` is acyclic on the mailbox sends. -/
def mboxL (L : List (Ev Q)) : Bool :=
  let S := L.filter fun a => decide (a.SendOf .mbox)
  Condpor.Targets.acyclicBF (fun a b => decide (b ∈ S) && (G.hbL L a b || decide (G.Forced a b))) S

end Graph

/-- SC with all four models and atomicity. -/
def consAllX {Q : Type} [DecidableEq Q] [Membership Val Q] (P : XProg Q) (G : Graph Q) : Prop :=
  G.ConsAll ∧ P.Atomic G

end Mixed.Pf
