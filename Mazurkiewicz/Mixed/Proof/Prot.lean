import Mazurkiewicz.Mixed.Proof.Alg
import Mazurkiewicz.Must.Optimal

/-!
# Mixed: protection for writes

Mirrors `Must/Optimal.lean` (`BwRead`, `Prot`, `find_bw`, `bw_porf`, `prot_not_del`,
`not_prot_r`). A backward read is now a message read **or a memory read** of an event later in
the insertion order (protection for writes): a write read backward is a write that
revisited, and the guard `RevisitCondition` of a deleted write (no reader in `Previous`) protects
it as the receive guard protects a send. `rtg_cross` is reused from `Must`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace Mixed.Pf

open Relation Graph

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : ModelX Q} {P : Program Q} {tie : Tie Q}

namespace Config

/-- `y` reads `x` (message or memory), and `y` precedes `x` in the insertion order. -/
def BwRead (c : Config Q) (y x : Ev Q) : Prop :=
  (c.G.rfRel x y ∨ c.G.mrfRel x y) ∧ c.pos y < c.pos x

/-- `x` is protected: causally before (or equal to) an event read backward. -/
def Prot (c : Config Q) (x : Ev Q) : Prop :=
  ∃ x' y, ReflTransGen c.G.porfStep x x' ∧ c.BwRead y x'

variable {c : Config Q}

/-- A step of causality backward in the insertion order is a (message or memory) read. -/
theorem InvE.read_of_porfStep_lt (hc : c.InvE M P) {u v : Ev Q} (h : c.G.porfStep u v)
    (hlt : c.pos v < c.pos u) : c.G.rfRel u v ∨ c.G.mrfRel u v := by
  rcases h with h | h | h
  · exact absurd (hc.pos_lt h) (by omega)
  · exact Or.inl h
  · exact Or.inr h

/-- Must's `InvE.find_bw`. -/
theorem InvE.find_bw (hc : c.InvE M P) {p : ℕ} {a x' y : Ev Q} (ha : p < c.pos a)
    (h : ReflTransGen c.G.porfStep a x') (hy : c.BwRead y x') :
    ∃ u v, ReflTransGen c.G.porfStep a u ∧ c.BwRead v u ∧ p < c.pos u := by
  by_cases hx : p < c.pos x'
  · exact ⟨x', y, h, hy, hx⟩
  · obtain ⟨u, v, h1, h2, h3, h4⟩ := Must.rtg_cross c.pos p h ha (by omega)
    exact ⟨u, v, h1, ⟨hc.read_of_porfStep_lt h2 (by omega), by omega⟩, h3⟩

variable {H : Config Q} {r e : Ev Q}

/-- Must's `bw_porf`: an event read backward and placed after `r` is causally before the
revisitor `e` (a deleted send or write with a reader in `Previous` violates its guard). -/
theorem bw_porf (hH : H.InvE M P) (hg : RevGuard tie H r e)
    (hread : ∀ r', H.G.rf r' ≠ some (.snd e) ∧ H.G.mrf r' ≠ some (.w e)) {u v : Ev Q}
    (huv : H.BwRead v u) (hru : H.pos r < H.pos u) : H.G.porf u e := by
  by_contra hn
  obtain ⟨hrd, hlt⟩ := huv
  have huE : u ∈ H.G.events := by
    rcases hrd with ⟨-, hrf⟩ | ⟨-, hm⟩
    · exact hH.wf.rf_mem _ _ hrf
    · exact (hH.wf.mrf_mem _ _ hm).1
  have hv : v ∈ H.G.events := by
    rcases hrd with ⟨hv, -⟩ | ⟨hv, -⟩ <;> exact hv
  have hus : u ≠ e := by
    rintro rfl
    rcases hrd with ⟨-, hrf⟩ | ⟨-, hm⟩
    · exact (hread v).1 hrf
    · exact (hread v).2 hm
  have hdel : u ∈ H.del r e := mem_del.mpr ⟨huE, hus, hru, hn⟩
  have hcond := hg.cond u (Finset.mem_insert_of_mem hdel)
  have hvprev : v ∈ H.prev u e := mem_prev.mpr ⟨hv, Or.inl hlt.le⟩
  rcases hrd with ⟨-, hrf⟩ | ⟨-, hm⟩
  · exact RevCond.of_send hcond (hH.wf.rf_match _ _ hrf).isSend v hvprev
      (hH.wf.rf_some hrf).2 hrf
  · obtain ⟨-, x, -, hx⟩ := hH.wf.mrf_mem _ _ hm
    exact RevCond.of_write hcond hx.isWrite v hvprev hm

/-- Must's `prot_not_del`: no protected event is deleted by a guarded revisit. -/
theorem prot_not_del (hH : H.InvE M P) (hg : RevGuard tie H r e)
    (hread : ∀ r', H.G.rf r' ≠ some (.snd e) ∧ H.G.mrf r' ≠ some (.w e)) {x : Ev Q}
    (hx : H.Prot x) : x ∉ H.del r e := by
  intro hd
  obtain ⟨-, -, hrx, hn⟩ := mem_del.mp hd
  obtain ⟨x', y, hxx', hy⟩ := hx
  obtain ⟨u, v, hxu, hvu, hru⟩ := hH.find_bw hrx hxx' hy
  exact hn (TransGen.trans_right hxu (bw_porf hH hg hread hvu hru))

/-- The source of a read is a send or a write. -/
theorem src_kind (hH : H.InvE M P) {u v : Ev Q} (h : H.G.rfRel u v ∨ H.G.mrfRel u v) :
    u.IsSend ∨ u.IsWrite := by
  rcases h with ⟨-, hrf⟩ | ⟨-, hm⟩
  · exact Or.inl (hH.wf.rf_match _ _ hrf).isSend
  · obtain ⟨-, x, -, hx⟩ := hH.wf.mrf_mem _ _ hm
    exact Or.inr hx.isWrite

/-- Must's `not_prot_r`: the revisited receive or read is not protected. -/
theorem not_prot_r (hH : H.InvE M P) (hg : RevGuard tie H r e)
    (hread : ∀ r', H.G.rf r' ≠ some (.snd e) ∧ H.G.mrf r' ≠ some (.w e)) : ¬ H.Prot r := by
  have hrk : r.IsRecv ∨ r.IsRead := by
    rcases hg.target with ⟨h, -⟩ | ⟨x, h, -⟩
    · exact Or.inl h
    · exact Or.inr h.isRead
  have hnsw : ∀ {u}, u = r → ¬ (u.IsSend ∨ u.IsWrite) := by
    rintro u rfl (h | h) <;> rcases hrk with h' | h'
    · exact h.not_isRecv h'
    · exact h'.not_isSend h
    · exact h.not_isRecv h'
    · exact h'.not_isWrite h
  rintro ⟨x', y, hrx, hy⟩
  rcases hrx.cases_head with rfl | ⟨w, hrw, hwx⟩
  · exact hnsw rfl (src_kind hH hy.1)
  · have hpo : H.pos r < H.pos w := by
      rcases hrw with h | h | h
      · exact hH.pos_lt h
      · exact absurd (src_kind hH (Or.inl h)) (hnsw rfl)
      · exact absurd (src_kind hH (Or.inr h)) (hnsw rfl)
    obtain ⟨u, v, hwu, hvu, hru⟩ := hH.find_bw hpo hwx hy
    exact hg.nporf (TransGen.head' hrw (ReflTransGen.trans hwu
      (TransGen.to_reflTransGen (bw_porf hH hg hread hvu hru))))

end Config

end Mixed.Pf
