import Mazurkiewicz.Mixed.Proof.RevReplay

/-!
# Mixed: the revisit of a step (`revCond_iff_replay_stepX`)

Mirrors `Must/AlgInv.lean` (`exec_add`, `Inv.add`, `addSend_facts`) and the end of
`Must/ReplayRev.lean` (`revCond_iff_replay_step`). The guard configuration of a revisit by
`e = next(c)` is `H = c.add e none none none`: a send, or a write placed **co-last**, the maximal
placement; `RevisitCondition(H, e, e)` holds for both (`revCond_self_send`,
`revCond_self_write`), so Must's guard `cond_s` is vacuous here.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false
set_option linter.flexible false

namespace Mixed.Pf

open Relation Graph

variable {Q : Type} [DecidableEq Q] [Membership Val Q]
variable {M : ModelX Q} {P : Program Q} {tie : Tie Q}

/-- Adding the next event of a thread to an execution gives an execution (Must's
`Program.exec_add`). -/
theorem Program.exec_add {G : Graph Q} (hE : P.Exec G) (hG : G.Wf) {t : Tid}
    {e : Ev Q} (hn : P.nextEv G t = some e) (src : Option (Src Q)) (msrc : Option (MSrc Q))
    (out : Option Val) : P.Exec (G.add e src msrc out) := by
  have hidx := P.idx_of_nextEv hn
  have heG := hG.not_mem_of_idx_eq_cnt hidx
  have hagree : ∀ i, i ≤ e.idx → ∀ u : Tid,
      (G.add e src msrc out).traceBefore P.init u i = G.traceBefore P.init u i := by
    intro i hi u
    refine traceBefore_congr fun j hj => retAt_congr (fun y h1 h2 => ?_) (fun y hy h1 h2 => ?_)
    · rw [add_events, Finset.mem_insert]
      constructor
      · rintro (rfl | h)
        · omega
        · exact h
      · exact Or.inr
    · have hne : y ≠ e := by rintro rfl; omega
      rw [add_rf, add_mrf, add_nd, Function.update_of_ne hne, Function.update_of_ne hne,
        Function.update_of_ne hne]
      exact ⟨rfl, rfl, rfl⟩
  intro x hx
  rw [add_events, Finset.mem_insert] at hx
  rcases hx with rfl | hx
  · unfold Program.nextEv at hn
    obtain ⟨l, hl, rfl⟩ := Option.map_eq_some_iff.mp hn
    rw [hagree _ le_rfl]
    exact hl
  · have hlt : x.idx < G.cnt x.tid := hG.idx_lt_cnt hx
    have key : (G.add e src msrc out).traceBefore P.init x.tid x.idx =
        G.traceBefore P.init x.tid x.idx := by
      refine traceBefore_congr fun j hj => retAt_congr (fun y h1 h2 => ?_) (fun y hy h1 h2 => ?_)
      · rw [add_events, Finset.mem_insert]
        constructor
        · rintro (rfl | h)
          · rw [h1] at hidx; omega
          · exact h
        · exact Or.inr
      · have hne : y ≠ e := by
          rintro rfl
          rw [h1] at hidx
          omega
        rw [add_rf, add_mrf, add_nd, Function.update_of_ne hne, Function.update_of_ne hne,
          Function.update_of_ne hne]
        exact ⟨rfl, rfl, rfl⟩
    rw [key]
    exact hE x hx

namespace Config

variable {c : Config Q}

/-- Must's `Inv.add`. -/
theorem InvE.add (hc : c.InvE M P) {t : Tid} {e : Ev Q} (hn : P.nextEv c.G t = some e)
    {src : Option (Src Q)} {msrc : Option (MSrc Q)} {out : Option Val}
    (hcons : M.cons (c.G.add e src msrc out)) : (c.add e src msrc out).InvE M P := by
  have hidx := P.idx_of_nextEv hn
  have heG := hc.wf.not_mem_of_idx_eq_cnt hidx
  have heo : e ∉ c.order := fun h => heG ((hc.mem e).mp h)
  refine ⟨?_, ?_, ?_, M.wf _ hcons, Program.exec_add hc.exec hc.wf hn src msrc out, hcons⟩
  · refine List.nodup_append.mpr ⟨hc.nodup, List.nodup_singleton e, fun a ha b hb => ?_⟩
    rw [List.mem_singleton] at hb
    subst hb
    exact fun h => heo (h ▸ ha)
  · intro x
    simp only [Config.add, List.mem_append, List.mem_singleton, add_events, Finset.mem_insert,
      hc.mem]
    exact or_comm
  · refine List.pairwise_append.mpr ⟨?_, List.pairwise_singleton _ e, fun a ha b hb => ?_⟩
    · refine hc.po.imp_of_mem fun ha hb h h' => h ?_
      exact ⟨(hc.mem _).mp hb, (hc.mem _).mp ha, h'.2.2⟩
    · rw [List.mem_singleton] at hb
      subst hb
      rintro ⟨-, hb, ht, hi⟩
      simp only [Config.add, add_events, Finset.mem_insert] at hb
      rcases hb with rfl | hb
      · omega
      · have := hc.wf.idx_lt_of_idx_eq_cnt hidx hb ht.symm
        omega

/-- The revisiting send or write added by a step: an event of `H`, unread, last in the order
(Must's `addSend_facts`). -/
theorem add_facts (hc : c.InvE M P) {t : Tid} {e : Ev Q} (hn : P.nextEv c.G t = some e) :
    e ∈ (c.add e none none none).G.events ∧
      (∀ r', (c.add e none none none).G.rf r' ≠ some (.snd e) ∧
        (c.add e none none none).G.mrf r' ≠ some (.w e)) ∧
      ∀ x ∈ (c.add e none none none).G.events, x ≠ e →
        (c.add e none none none).pos x < (c.add e none none none).pos e := by
  have hidx := P.idx_of_nextEv hn
  have heG := hc.wf.not_mem_of_idx_eq_cnt hidx
  have hsc : e ∉ c.order := fun h => heG ((hc.mem e).mp h)
  refine ⟨Finset.mem_insert_self _ _, fun r' => ⟨fun h => ?_, fun h => ?_⟩, fun x hx hxs => ?_⟩
  · simp only [Config.add, add_rf] at h
    by_cases hr : r' = e
    · rw [hr, Function.update_self] at h; cases h
    · rw [Function.update_of_ne hr] at h
      exact heG (hc.wf.rf_mem _ _ h)
  · simp only [Config.add, add_mrf] at h
    by_cases hr : r' = e
    · rw [hr, Function.update_self] at h; cases h
    · rw [Function.update_of_ne hr] at h
      exact heG (hc.wf.mrf_mem _ _ h).1
  · have hxc : x ∈ c.order := (hc.mem x).mpr ((Finset.mem_insert.mp hx).resolve_left hxs)
    simp only [Config.pos, Config.add, List.idxOf_append_of_mem hxc,
      List.idxOf_append_of_notMem hsc, List.idxOf_cons_self]
    exact (List.idxOf_lt_length_of_mem hxc).trans_le (Nat.le_add_right _ _)

end Config

open Config

/-- `revCond_iff_replay_stepX`: for the revisit by `e = next(c)` (a send, or a write placed
`co`-last), the guards `RevisitCondition(H, d, e)` for `d ∈ Deleted ∪ {r}` and
`RevisitCondition(H, e, e)` hold iff `K` is `porf`-closed and the canonical replay from `H|K`
of `r :: Deleted` reproduces the graph of `c` (Must's `revCond_iff_replay_step`). -/
theorem revCond_iff_replay_step {M : Model Q} (hT : TieQ9 M tie) {c : Config Q} (hc : c.Inv M P) {e r : Ev Q}
    (hn : M.nextP P c.G = some e) (hek : e.IsSend ∨ e.IsWrite)
    (hr : r ∈ (c.add e none none none).G.events) (hrk : r.IsRecv ∨ r.IsRead)
    (hnp : ¬ (c.add e none none none).G.porf r e) :
    ((∀ d ∈ insert r ((c.add e none none none).del r e), RevCond tie (c.add e none none none) d e) ∧
        RevCond tie (c.add e none none none) e e) ↔
      (c.add e none none none).G.Closed ((c.add e none none none).base r e) ∧
        Replay tie P ((c.add e none none none).G.restrict ((c.add e none none none).base r e))
          (r :: (c.add e none none none).delList r e) c.G := by
  obtain ⟨t, ht⟩ := Model.exists_nextEv_of_nextP hn
  have hidx := P.idx_of_nextEv ht
  have hcons : M.cons (c.G.add e none none none) := by
    rcases hek with hS | hW
    · exact M.ext_send _ e hc.cons hidx hS
    · obtain ⟨x, hx⟩ := hW.exists_loc
      exact M.ext_write _ e x hc.cons hidx hx
  have hH := hc.add ht hcons
  obtain ⟨hs, hread, hlast⟩ := add_facts hc ht
  have hrem : (c.add e none none none).G.remove {e} = c.G := hc.wf.remove_add hidx
  have hself : RevCond tie (c.add e none none none) e e := by
    rcases hek with hS | hW
    · exact revCond_self_send hS fun r' => (hread r').1
    · obtain ⟨x, hx⟩ := hW.exists_loc
      refine revCond_self_write hx hH.wf (fun r' => (hread r').2) ?_
      change ((c.G.add e none none none).co x).getLast? = some e
      rw [add_co, if_pos hx, List.getLast?_concat]
  rw [← hrem, ← revCond_iff_replay hT hH hs hek hread hlast hr hrk hnp]
  exact ⟨fun h => h.1, fun h => ⟨h, hself⟩⟩

end Mixed.Pf
