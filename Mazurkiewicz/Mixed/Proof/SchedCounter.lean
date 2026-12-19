import Mazurkiewicz.Mixed.Proof.SchedExcl
import Mazurkiewicz.Mixed.Proof.ExclCount

/-!
# Mixed with exclusive accesses: the mate rule is needed for completeness

`XW4` is three fetch-and-adds on one location; its semantics has six graphs (`XW4_semE`). The
scheduler `nextRot` (the `|G|`-th available event, cyclically) is of the class `Sched`, but it
does not obey the mate rule: it may schedule another thread between the read and the write of a
fetch-and-add. The explorer with this scheduler completes and reports four configurations
(`XW4_rot_run`, by evaluation in the kernel). By the explorer's specification for every
scheduler (soundness and uniqueness, which need no mate rule), the reported configurations are
all the reached terminal ones; so two graphs of the semantics are reached by no terminal
configuration (`XW4_rot_incomplete`). Soundness and uniqueness hold for this scheduler; only
completeness fails.
-/

namespace Mixed.Pf.ExclWitness

open Mixed.Pf

/-- The run on `XW4` with the scheduler `nextRot`: no exhaustion, 4 reported configurations. -/
theorem XW4_rot_run :
    (exploreX (succB (consSCXB XW4) (tieXC .least XW4) (nextRotC XW4)) 100).exhausted = false ∧
      (exploreX (succB (consSCXB XW4) (tieXC .least XW4) (nextRotC XW4)) 100).reported.length =
        4 := by
  decide +kernel

/-- **Without the mate rule the search is incomplete**: `nextRot` is a scheduler of the class
`Sched` for `scX XW4`, and some graph of the semantics is the graph of no reached configuration
without next event. -/
theorem XW4_rot_incomplete :
    Sched (scX XW4) XW4.toProgram ((scX XW4).nextRot XW4.toProgram) ∧
      ∃ G, (scX XW4).SemE XW4.toProgram G ∧
        ¬ ∃ c, ReachN (scX XW4) (tieOfX (scX XW4) .least) ((scX XW4).nextRot XW4.toProgram) c ∧
          c.G = G ∧ (scX XW4).nextRot XW4.toProgram c.G = none := by
  classical
  refine ⟨sched_nextRot, ?_⟩
  by_contra hall
  push Not at hall
  obtain ⟨hnd, hrm, -, -⟩ := exploreSched_search_of_not_exhausted (consB := consSCXB XW4)
    (tieB := tieXC .least XW4) (nextB := nextRotC XW4) sched_nextRot
    (tieQ9E_tieOfX (scX XW4) .least) (lockSysX_bounded _ _ _ _ _)
    (fun _ hS hC => consSCXB_iff XW4 hS hC) (fun _ hS hC e => tieXC_eq .least XW4 hS hC e)
    (fun _ hS hC => nextRotC_eq XW4 hS hC) XW4_rot_run.1
  have hsub : {G | (scX XW4).SemE XW4.toProgram G} ⊆
      (((exploreX (succB (consSCXB XW4) (tieXC .least XW4) (nextRotC XW4)) 100).reported.map
        Config.G).toFinset : Set (Graph Must.VPred)) := by
    intro G hG
    obtain ⟨c, hc, hcG, hn⟩ := hall G hG
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    exact ⟨c, (hrm c).mpr ⟨hc, hn⟩, hcG⟩
  have h := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [XW4_semE, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_map,
    XW4_rot_run.2] at h
  omega

end Mixed.Pf.ExclWitness
