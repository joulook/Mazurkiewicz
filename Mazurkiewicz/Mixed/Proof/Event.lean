import Mazurkiewicz.Must.Event
import Mazurkiewicz.Trust.Event

/-!
# Mixed M1: events with messages and shared memory

The labels are Must's plus `read x` and `write x v`. The message labels are Must's `Must.Lab Q`
and the memory labels are Trust's `Trust.Act`, both imported unchanged; a mixed label is one of
the two (`Lab.msg`, `Lab.mem`). `Tid`, `Val` are Must's, `Loc` is Trust's (all `ℕ`).

* `Ev Q` = `⟨tid, idx, lab⟩` as Must's `Must.Ev`, with the mixed label. Must's events embed by
  `Ev.ofMust` (`lab := .msg l`), injectively; the kind predicates and `Matches` of a message
  event are Must's on `Ev.toMust` (`isRecv_ofMust` etc., by `Iff.rfl`).
* No exclusive accesses (M1 scope): a memory event is a read or a write, never both.
-/

namespace Mixed.Pf

export Must (Tid Val Comm RAttr VPred)
export Trust (Loc)

/-- Mixed labels: a Must message label or a Trust memory label. -/
inductive Lab (Q : Type)
  /-- a message, block, error or ND label of Must -/
  | msg (l : Must.Lab Q)
  /-- `R(x)` or `W(x, v)` of Trust -/
  | mem (a : Trust.Act)
  deriving DecidableEq

/-- A mixed event `⟨t, i, l⟩` (Must's `Ev` with the mixed label). -/
structure Ev (Q : Type) where
  /-- the thread -/
  tid : Tid
  /-- the index in the thread, from `0` -/
  idx : ℕ
  /-- the label -/
  lab : Lab Q
  deriving DecidableEq

variable {Q : Type}

namespace Lab

/-- The Must label, if any. -/
def toMust? : Lab Q → Option (Must.Lab Q)
  | msg l => some l
  | mem _ => none

/-- A predicate on Must labels, false on memory labels. -/
def LiftM (p : Must.Lab Q → Prop) : Lab Q → Prop
  | msg l => p l
  | mem _ => False

/-- A predicate on Trust labels, false on message labels. -/
def LiftT (p : Trust.Act → Prop) : Lab Q → Prop
  | msg _ => False
  | mem a => p a

instance {p : Must.Lab Q → Prop} [DecidablePred p] : DecidablePred (LiftM p) := fun l => by
  cases l <;> unfold LiftM <;> infer_instance
instance {p : Trust.Act → Prop} [DecidablePred p] : DecidablePred (LiftT (Q := Q) p) := fun l => by
  cases l <;> unfold LiftT <;> infer_instance

/-- The location of a memory label. -/
def loc? : Lab Q → Option Loc
  | msg _ => none
  | mem a => some a.loc

end Lab

namespace Ev

/-- The Must event with the same identity, for a message label (`⊥`-free: memory labels give
`none`). -/
def toMust? (e : Ev Q) : Option (Must.Ev Q) := e.lab.toMust?.map (fun l => ⟨e.tid, e.idx, l⟩)

/-- Must's events are mixed events with a message label. -/
def ofMust (e : Must.Ev Q) : Ev Q := ⟨e.tid, e.idx, .msg e.lab⟩

theorem ofMust_injective : Function.Injective (ofMust (Q := Q)) := by
  intro a b h
  cases a; cases b
  simp only [ofMust, mk.injEq, Lab.msg.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

@[simp] theorem toMust?_ofMust (e : Must.Ev Q) : (ofMust e).toMust? = some e := by
  cases e; rfl

/-- `e` is a receive (Must's `IsRecv`). -/
def IsRecv (e : Ev Q) : Prop := e.lab.LiftM Must.Lab.IsRecv
/-- `e` is a send. -/
def IsSend (e : Ev Q) : Prop := e.lab.LiftM Must.Lab.IsSend
/-- `e` is an ND event. -/
def IsND (e : Ev Q) : Prop := e.lab.LiftM Must.Lab.IsND
/-- `e` is a blocking receive. -/
def IsRecvB (e : Ev Q) : Prop := e.lab.LiftM Must.Lab.IsRecvB
/-- `e` is a non-blocking receive. -/
def IsRecvNB (e : Ev Q) : Prop := e.lab.LiftM Must.Lab.IsRecvNB
/-- `e` is block or error. -/
def IsLoc (e : Ev Q) : Prop := e.lab.LiftM Must.Lab.IsLoc
/-- `e` is a read (Trust's `IsRead`). -/
def IsRead (e : Ev Q) : Prop := e.lab.LiftT Trust.Act.IsRead
/-- `e` is a write. -/
def IsWrite (e : Ev Q) : Prop := e.lab.LiftT Trust.Act.IsWrite
/-- `e` is a read of `x`. -/
def IsReadOf (e : Ev Q) (x : Loc) : Prop := e.lab = .mem (.read x)
/-- `e` is a write to `x`. -/
def IsWriteOf (e : Ev Q) (x : Loc) : Prop := ∃ v, e.lab = .mem (.write x v)

/-- The set of an ND event. -/
def ndSet (e : Ev Q) : Finset Val :=
  match e.lab with
  | .msg l => l.ndSet
  | .mem _ => ∅

/-- The value written by a write event (`0` otherwise). -/
def wval (e : Ev Q) : Val :=
  match e.lab with
  | .mem (.write _ v) => v
  | _ => 0

instance : DecidablePred (IsRecv (Q := Q)) := fun e => by unfold IsRecv; infer_instance
instance : DecidablePred (IsSend (Q := Q)) := fun e => by unfold IsSend; infer_instance
instance : DecidablePred (IsND (Q := Q)) := fun e => by unfold IsND; infer_instance
instance : DecidablePred (IsRecvB (Q := Q)) := fun e => by unfold IsRecvB; infer_instance
instance : DecidablePred (IsRecvNB (Q := Q)) := fun e => by unfold IsRecvNB; infer_instance
instance : DecidablePred (IsLoc (Q := Q)) := fun e => by unfold IsLoc; infer_instance
instance : DecidablePred (IsRead (Q := Q)) := fun e => by unfold IsRead; infer_instance
instance : DecidablePred (IsWrite (Q := Q)) := fun e => by unfold IsWrite; infer_instance
instance [DecidableEq Q] (x : Loc) : DecidablePred (fun e : Ev Q => IsReadOf e x) := fun e => by
  unfold IsReadOf; infer_instance
instance (x : Loc) : DecidablePred (fun e : Ev Q => IsWriteOf e x) := fun e => by
  unfold IsWriteOf
  rcases e with ⟨t, i, l⟩
  cases l with
  | msg l => exact isFalse (by rintro ⟨v, h⟩; cases h)
  | mem a =>
    cases a with
    | read y => exact isFalse (by rintro ⟨v, h⟩; cases h)
    | write y v =>
      exact if h : y = x then isTrue ⟨v, by simp [h]⟩
        else isFalse (by rintro ⟨w, hw⟩; exact h (Trust.Act.write.inj (Lab.mem.inj hw)).1)

/-! ### Kind lemmas (from Must's and Trust's) -/

theorem isRecv_ofMust (e : Must.Ev Q) : (ofMust e).IsRecv ↔ e.IsRecv := Iff.rfl
theorem isSend_ofMust (e : Must.Ev Q) : (ofMust e).IsSend ↔ e.IsSend := Iff.rfl
theorem isND_ofMust (e : Must.Ev Q) : (ofMust e).IsND ↔ e.IsND := Iff.rfl
theorem isRecvB_ofMust (e : Must.Ev Q) : (ofMust e).IsRecvB ↔ e.IsRecvB := Iff.rfl
theorem isRecvNB_ofMust (e : Must.Ev Q) : (ofMust e).IsRecvNB ↔ e.IsRecvNB := Iff.rfl
theorem isLoc_ofMust (e : Must.Ev Q) : (ofMust e).IsLoc ↔ e.IsLoc := Iff.rfl
theorem not_isRead_ofMust (e : Must.Ev Q) : ¬ (ofMust e).IsRead := id
theorem not_isWrite_ofMust (e : Must.Ev Q) : ¬ (ofMust e).IsWrite := id
@[simp] theorem ndSet_ofMust (e : Must.Ev Q) : (ofMust e).ndSet = e.ndSet := rfl

variable {e : Ev Q}

/-- Lift a Must kind implication. -/
theorem liftM_imp {p q : Must.Lab Q → Prop} (h : ∀ l, p l → q l) :
    e.lab.LiftM p → e.lab.LiftM q := by
  cases hl : e.lab <;> simp only [Lab.LiftM] <;> [exact h _; exact id]

/-- Lift a Must kind exclusion. -/
theorem liftM_not {p q : Must.Lab Q → Prop} (h : ∀ l, p l → ¬ q l) :
    e.lab.LiftM p → ¬ e.lab.LiftM q := by
  cases hl : e.lab <;> simp only [Lab.LiftM] <;> [exact h _; exact fun h => h.elim]

theorem IsRecvB.isRecv : e.IsRecvB → e.IsRecv := liftM_imp fun _ => Must.Lab.IsRecvB.isRecv
theorem IsRecvNB.isRecv : e.IsRecvNB → e.IsRecv := liftM_imp fun _ => Must.Lab.IsRecvNB.isRecv
theorem not_isRecvB_of_isRecvNB : e.IsRecvNB → ¬ e.IsRecvB :=
  liftM_not fun _ => Must.Lab.not_isRecvB_of_isRecvNB
theorem IsRecv.recvB_or_recvNB (h : e.IsRecv) : e.IsRecvB ∨ e.IsRecvNB := by
  unfold IsRecv at h; unfold IsRecvB IsRecvNB
  cases hl : e.lab with
  | msg l => rw [hl] at h; exact Must.Lab.IsRecv.recvB_or_recvNB h
  | mem _ => rw [hl] at h; exact h.elim
theorem IsSend.not_isRecv : e.IsSend → ¬ e.IsRecv := liftM_not fun _ => Must.Lab.IsSend.not_isRecv
theorem IsSend.not_isND : e.IsSend → ¬ e.IsND := liftM_not fun _ => Must.Lab.IsSend.not_isND
theorem IsND.not_isRecv : e.IsND → ¬ e.IsRecv := liftM_not fun _ => Must.Lab.IsND.not_isRecv
theorem IsLoc.not_isRecv : e.IsLoc → ¬ e.IsRecv := liftM_not fun _ => Must.Lab.IsLoc.not_isRecv
theorem IsLoc.not_isND : e.IsLoc → ¬ e.IsND := liftM_not fun _ => Must.Lab.IsLoc.not_isND
theorem IsRecv.not_isND : e.IsRecv → ¬ e.IsND := liftM_not fun _ => Must.Lab.IsRecv.not_isND

/-- A message predicate excludes memory events. -/
theorem liftM_not_mem {p : Must.Lab Q → Prop} {a : Trust.Act} (h : e.lab = .mem a) :
    ¬ e.lab.LiftM p := by rw [h]; exact id

theorem IsRead.not_liftM {p : Must.Lab Q → Prop} (h : e.IsRead) : ¬ e.lab.LiftM p := by
  unfold IsRead at h; cases hl : e.lab with
  | msg _ => rw [hl] at h; exact h.elim
  | mem _ => exact id

theorem IsWrite.not_liftM {p : Must.Lab Q → Prop} (h : e.IsWrite) : ¬ e.lab.LiftM p := by
  unfold IsWrite at h; cases hl : e.lab with
  | msg _ => rw [hl] at h; exact h.elim
  | mem _ => exact id

theorem IsRead.not_isWrite (h : e.IsRead) : ¬ e.IsWrite := by
  unfold IsRead at h; unfold IsWrite; cases hl : e.lab with
  | msg _ => rw [hl] at h; exact h.elim
  | mem a => rw [hl] at h; exact fun h' => Trust.Act.not_isRead_and_isWrite a ⟨h, h'⟩

theorem isReadOf_iff {x : Loc} : e.IsReadOf x ↔ e.IsRead ∧ e.lab.loc? = some x := by
  unfold IsReadOf IsRead; cases e.lab with
  | msg _ => simp [Lab.LiftT, Lab.loc?]
  | mem a => cases a <;> simp [Lab.LiftT, Lab.loc?, Trust.Act.IsRead, Trust.Act.loc]

theorem isWriteOf_iff {x : Loc} : e.IsWriteOf x ↔ e.IsWrite ∧ e.lab.loc? = some x := by
  unfold IsWriteOf IsWrite; cases e.lab with
  | msg _ => simp [Lab.LiftT, Lab.loc?]
  | mem a => cases a <;> simp [Lab.LiftT, Lab.loc?, Trust.Act.IsWrite, Trust.Act.loc]

theorem IsWriteOf.isWrite {x : Loc} (h : e.IsWriteOf x) : e.IsWrite := (isWriteOf_iff.mp h).1
theorem IsReadOf.isRead {x : Loc} (h : e.IsReadOf x) : e.IsRead := (isReadOf_iff.mp h).1

theorem IsWriteOf.loc_eq {x y : Loc} (hx : e.IsWriteOf x) (hy : e.IsWriteOf y) : x = y := by
  have := (isWriteOf_iff.mp hx).2
  rw [(isWriteOf_iff.mp hy).2] at this
  exact (Option.some.inj this).symm

theorem IsReadOf.loc_eq {x y : Loc} (hx : e.IsReadOf x) (hy : e.IsReadOf y) : x = y := by
  have := (isReadOf_iff.mp hx).2
  rw [(isReadOf_iff.mp hy).2] at this
  exact (Option.some.inj this).symm

theorem IsReadOf.not_isWrite {x : Loc} (h : e.IsReadOf x) : ¬ e.IsWrite := h.isRead.not_isWrite

theorem IsWriteOf.not_isRead {x : Loc} (h : e.IsWriteOf x) : ¬ e.IsRead :=
  fun h' => h'.not_isWrite h.isWrite

theorem IsRead.not_isRecv (h : e.IsRead) : ¬ e.IsRecv := h.not_liftM
theorem IsRead.not_isSend (h : e.IsRead) : ¬ e.IsSend := h.not_liftM
theorem IsRead.not_isND (h : e.IsRead) : ¬ e.IsND := h.not_liftM
theorem IsRead.not_isLoc (h : e.IsRead) : ¬ e.IsLoc := h.not_liftM
theorem IsRead.not_isRecvB (h : e.IsRead) : ¬ e.IsRecvB := h.not_liftM
theorem IsRead.not_isRecvNB (h : e.IsRead) : ¬ e.IsRecvNB := h.not_liftM
theorem IsWrite.not_isRecv (h : e.IsWrite) : ¬ e.IsRecv := h.not_liftM
theorem IsWrite.not_isSend (h : e.IsWrite) : ¬ e.IsSend := h.not_liftM
theorem IsWrite.not_isND (h : e.IsWrite) : ¬ e.IsND := h.not_liftM
theorem IsWrite.not_isLoc (h : e.IsWrite) : ¬ e.IsLoc := h.not_liftM
theorem IsWrite.not_isRecvB (h : e.IsWrite) : ¬ e.IsRecvB := h.not_liftM
theorem IsWrite.not_isRecvNB (h : e.IsWrite) : ¬ e.IsRecvNB := h.not_liftM
theorem IsWrite.not_isRead (h : e.IsWrite) : ¬ e.IsRead := fun h' => h'.not_isWrite h

/-- A read has a location. -/
theorem IsRead.exists_loc (h : e.IsRead) : ∃ x, e.IsReadOf x := by
  unfold IsRead at h; unfold IsReadOf; cases hl : e.lab with
  | msg _ => rw [hl] at h; exact h.elim
  | mem a => rw [hl] at h; cases a with
    | read x => exact ⟨x, rfl⟩
    | write _ _ => exact h.elim

/-- A write has a location. -/
theorem IsWrite.exists_loc (h : e.IsWrite) : ∃ x, e.IsWriteOf x := by
  unfold IsWrite at h; unfold IsWriteOf; cases hl : e.lab with
  | msg _ => rw [hl] at h; exact h.elim
  | mem a => rw [hl] at h; cases a with
    | read _ => exact h.elim
    | write x v => exact ⟨x, v, rfl⟩

/-- Every label is exactly one of: receive, send, ND, block or error, read, write. -/
theorem cases_kind (e : Ev Q) :
    e.IsRecv ∨ e.IsSend ∨ e.IsND ∨ e.IsLoc ∨ e.IsRead ∨ e.IsWrite := by
  unfold IsRecv IsSend IsND IsLoc IsRead IsWrite
  cases e.lab with
  | msg l =>
    rcases Must.Lab.cases_lab l with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  | mem a =>
    rcases Trust.Act.isRead_or_isWrite a with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

variable [Membership Val Q]

/-- `s` matches the receive `r`: Must's `Matches` on the Must events (false for memory events). -/
def Matches (s r : Ev Q) : Prop :=
  match s.lab, r.lab with
  | .msg ls, .msg lr => Must.Ev.Matches ⟨s.tid, s.idx, ls⟩ ⟨r.tid, r.idx, lr⟩
  | _, _ => False

instance [∀ (v : Val) (q : Q), Decidable (v ∈ q)] (s r : Ev Q) : Decidable (Matches s r) := by
  unfold Matches; split <;> infer_instance

theorem matches_ofMust (s r : Must.Ev Q) : Matches (ofMust s) (ofMust r) ↔ s.Matches r := Iff.rfl

theorem Matches.isSend {s r : Ev Q} (h : Matches s r) : s.IsSend := by
  unfold Matches at h; unfold IsSend
  split at h
  · next ls lr h1 _ => rw [h1]; exact (Must.Ev.Matches.isSend h :)
  · exact h.elim

theorem Matches.isRecv {s r : Ev Q} (h : Matches s r) : r.IsRecv := by
  unfold Matches at h; unfold IsRecv
  split at h
  · next ls lr _ h2 => rw [h2]; exact (Must.Ev.Matches.isRecv h :)
  · exact h.elim

end Ev

end Mixed.Pf
