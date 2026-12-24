import Mazurkiewicz.Mixed.Proof.Step
import Mazurkiewicz.Mixed.Proof.Prot
import Mazurkiewicz.Mixed.Proof.Del
import Mazurkiewicz.Mixed.Proof.Bridge
import Mazurkiewicz.Mixed.Proof.TrustBridge
import Mazurkiewicz.Mixed.Proof.M0Corr
import Mazurkiewicz.Mixed.Proof.Total
import Mazurkiewicz.Mixed.Proof.Paths
import Mazurkiewicz.Mixed.Proof.Forcing
import Mazurkiewicz.Mixed.Proof.Finite
import Mazurkiewicz.Mixed.Proof.M0Check
import Mazurkiewicz.Mixed.Proof.Ties
import Mazurkiewicz.Mixed.Proof.ExploreX
import Mazurkiewicz.Mixed.Proof.M0Prog
import Mazurkiewicz.Mixed.Proof.CrossX
import Mazurkiewicz.Mixed.Proof.ExclUnique
import Mazurkiewicz.Mixed.Proof.ExclCount
import Mazurkiewicz.Mixed.Proof.P2PModel
import Mazurkiewicz.Mixed.Proof.MixExec
import Mazurkiewicz.Mixed.Proof.MboxExec
import Mazurkiewicz.Mixed.Proof.SchedSearch
import Mazurkiewicz.Mixed.Proof.SchedExec
import Mazurkiewicz.Mixed.Proof.SchedMbox
import Mazurkiewicz.Mixed.Proof.SchedExcl
import Mazurkiewicz.Mixed.Proof.SchedCounter
import Mazurkiewicz.Mixed.Proof.SchedHist

/-! # Mixed: all proof modules, and the axioms of the main lemmas -/

open Mixed.Pf

#print axioms Model.sc
#print axioms Canon.cons
#print axioms Config.base_closed
#print axioms Config.revCond_iff_replay
#print axioms revCond_iff_replay_step
#print axioms replay_restrict_iff
#print axioms restrict_add_self_iff
#print axioms Config.revCond_self_write
#print axioms Config.prot_not_del
#print axioms Config.not_prot_r
#print axioms Config.DelHyp.del_iff
#print axioms Config.DelHyp.delList_eq
#print axioms Config.DelHyp.mem_base
#print axioms consSC_ofMust_iff
#print axioms Graph.wf_ofMust_iff
#print axioms consSC_ofTrust_iff
#print axioms Graph.wf_ofTrust_iff
#print axioms Graph.wf_iff_fin
#print axioms Graph.consSC_iff_fin
#print axioms Mixed.Corr.wfPfB_iff
#print axioms Mixed.Corr.consPfB_iff
#print axioms filter_insert_eq_iff

/-! ### The search -/

#print axioms StepX.inv
#print axioms ReachX.sound
#print axioms reported_mem_semX
#print axioms Graph.IsPrefixOf.co_eq
#print axioms Pfx.addAt_eq
#print axioms addAt_pos_unique
#print axioms Pfx.stepX_of_next
#print axioms next_prefix_case1X
#print axioms case2_nextEv_p₀
#print axioms case2_unreadX
#print axioms case2_readers_outX
#print axioms GetNextN.det
#print axioms ProdSeqN.det
#print axioms producers_lt
#print axioms card_le_of_bounded
#print axioms exists_avail_of_sPfx
#print axioms availM_stable
#print axioms exists_src_iff
#print axioms case1_existsX
#print axioms LoopInvN.delHyp
#print axioms LoopInvN.mem_base_eq
#print axioms LoopInvN.delList_eq
#print axioms LoopInvN.reader_mem_A
#print axioms LoopInvN.reader_mem_del
#print axioms loop_existsN
#print axioms LoopInv.eq_of_brk
#print axioms LoopInvN.brk_porf
#print axioms LoopInvN.brk_porf'
#print axioms LoopInvN.revGuard
#print axioms LoopInvN.revisit_graphS
#print axioms LoopInvN.revisit_graphW
#print axioms LoopInvN.exists_posAgree
#print axioms case2_existsN
#print axioms getNext_existsX
#print axioms prodSeq_existsX
#print axioms completeX
#print axioms reported_iff_semX
#print axioms optimalityX
#print axioms ReachX.eq_of_abs_eq

#print axioms StepX.co_filter
#print axioms StepSeq.co_filter
#print axioms StepSeq.prot
#print axioms no_revisit_of_prefix'
#print axioms StepSeq.prot_frozen
#print axioms after_frozen_step
#print axioms first_step_nr
#print axioms cons_delList
#print axioms Replay.split
#print axioms forced_case1
#print axioms case2_tau
#print axioms getNext_forced
#print axioms stepSeq_unique_of_pfx
#print axioms production_uniqueX
#print axioms StepX.pred_unique
#print axioms StepX.branch_inj
#print axioms StepX.desc_disjoint
#print axioms exec_finite
#print axioms reachX_finite
#print axioms stepX_wf
#print axioms tieQ9_pick
#print axioms tieQ9_least
#print axioms tieQ9_greatest
#print axioms tieQ9_ctx
#print axioms sc_least_sound
#print axioms sc_least_complete
#print axioms sc_least_reported_iff_sem
#print axioms sc_least_optimality
#print axioms sc_greatest_sound
#print axioms sc_greatest_complete
#print axioms sc_greatest_reported_iff_sem
#print axioms sc_greatest_optimality
#print axioms sc_ctx_sound
#print axioms sc_ctx_complete
#print axioms sc_ctx_reported_iff_sem
#print axioms sc_ctx_optimality
#print axioms succX_spec
#print axioms dfsX_spec
#print axioms exploreX_not_exhausted
#print axioms exploreX_spec
#print axioms exploreX_sound
#print axioms exploreX_spec_succX
#print axioms exploreX_spec_sc
#print axioms exists_fuel
#print axioms Mixed.Corr.progPf_bounded
#print axioms Mixed.Corr.sc_reported_iff_sem_m0
#print axioms Mixed.Corr.exploreX_spec_m0
#print axioms Graph.consSCB_iff
#print axioms Config.porfB_iff
#print axioms tieC_eq
#print axioms nextPC_eq
#print axioms revCondC_iff
#print axioms revGuardC_iff
#print axioms branchStepC_iff
#print axioms succC_spec
#print axioms exploreXC_spec
#print axioms exploreXC_sound
#print axioms exploreXC_spec_of_not_exhausted
#print axioms Mixed.Corr.exploreXC_spec_m0
#print axioms Mixed.Corr.exploreXC_m0_of_not_exhausted
#print axioms reachN_finite
#print axioms stepN_wf
#print axioms optimalityN
#print axioms completeE
#print axioms stepE_wf
#print axioms ReachE.exists_stepE
#print axioms reaches_fullE
#print axioms blocked_of_fruitlessE
#print axioms collision_of_blockedE
#print axioms collision_of_blocked_scX
#print axioms optimalityE
#print axioms ReachE.eq_of_abs_eq
#print axioms getNext_forced_of_path
#print axioms loop_path
#print axioms lockSysX_complete
#print axioms lockSysX_eq_of_abs_eq
#print axioms lockSysX_blocked_of_fruitless
#print axioms tieQ9E_tieOfX
#print axioms exploreEC_sound
#print axioms exploreEC_spec_of_not_exhausted
#print axioms exploreEC_spec
#print axioms semE_ncard_of_run
#print axioms ExclWitness.XW4_semE
#print axioms StepN.branch_inj
#print axioms succB_spec_inv
#print axioms exploreR_spec_of_not_exhausted

/-! ### Ordered messages per model -/

#print axioms Model.p2p
#print axioms Model.mix
#print axioms Model.fifo
#print axioms Graph.ConsOrd.ext_recvB
#print axioms Graph.ConsMix.addAt
#print axioms consMix_ofMust_iff
#print axioms consMix_ofMust_iff_comb
#print axioms reachX_mix_iff_sc
#print axioms reachX_mix_iff_p2p
#print axioms reachX_mix_iff_fifo
#print axioms Graph.consMixB_iff
#print axioms exploreMixC_spec
#print axioms mixX_extensible
#print axioms mixX_exclExtensible
#print axioms exploreMixEC_spec

/-! ### Mailbox messages -/

#print axioms Model.all
#print axioms Graph.ConsAll.ext_recvB
#print axioms Graph.ConsAll.restrict
#print axioms Graph.ConsAll.addAt_src
#print axioms Graph.Wf.addAt_src
#print axioms mbox_ofMust_iff
#print axioms consAll_ofMust_iff_comb
#print axioms reachX_all_iff_mix
#print axioms Graph.mbox_iff_acyclic
#print axioms Graph.mbox_iff_mboxL
#print axioms Graph.consAllB_iff
#print axioms all_complete
#print axioms all_optimality
#print axioms all_wf
#print axioms exploreAllC_spec
#print axioms semAll_ncard_of_run
#print axioms allX_extensible
#print axioms allX_exclExtensible
#print axioms allX_complete
#print axioms allX_optimality
#print axioms allX_wf
#print axioms exploreAllEC_spec
#print axioms semAllE_ncard_of_run

/-! ### Every scheduler -/

#print axioms sched_nextBy
#print axioms schedE_withMates
#print axioms schedE_nextE
#print axioms schedE_nextByE
#print axioms Sched.sound
#print axioms Sched.reported_mem_semE
#print axioms Sched.optimality
#print axioms Sched.eq_of_abs_eq
#print axioms Sched.reach_finite
#print axioms Sched.wf
#print axioms Sched.searchR
#print axioms Sched.reported_mem_sem
#print axioms Sched.complete
#print axioms Sched.reported_iff_sem
#print axioms Sched.reported_eq
#print axioms succB_specR
#print axioms exploreSched_sound
#print axioms exploreSched_not_exhausted
#print axioms exploreSched_search_of_not_exhausted
#print axioms exploreSched_spec_of_not_exhausted
#print axioms exploreSched_spec
#print axioms tieP2PC_eq
#print axioms usableP2PB_iff
#print axioms nextP2PC_eq
#print axioms succP2PC_spec
#print axioms exploreP2PC_spec
#print axioms exploreP2PC_spec_of_not_exhausted
#print axioms exploreSchedSC_spec_of_not_exhausted
#print axioms exploreSchedP2P_spec_of_not_exhausted
#print axioms exploreSchedMix_spec_of_not_exhausted
#print axioms reachN_congr
#print axioms reachN_p2p_iff_sc
#print axioms reachN_mix_iff_sc
#print axioms reachN_mix_iff_p2p
#print axioms reachN_mix_iff_fifo
#print axioms exploreSchedAll_spec_of_not_exhausted
#print axioms reachN_all_iff_mix
#print axioms nextBy_congr
#print axioms reachN_congr_nextBy
#print axioms reachN_p2p_iff_sc_sendRecv
#print axioms sendRecv_run
#print axioms sendRecv_p2p_reaches_recv

/-! ### Every scheduler with the mate rule -/

#print axioms next_of_mate
#print axioms isWrite_of_next_of_mate
#print axioms revisit_mate_eqN
#print axioms StepN.pairOrd_pendOrd
#print axioms ReachN.invE_pairOrd_pendOrd
#print axioms ReachN.pairOrd_pendOrd
#print axioms pendingN
#print axioms pair_order_betweenN
#print axioms mate_protect_revSN
#print axioms mate_protect_revWN
#print axioms base_excl_coreN
#print axioms base_pair_exclN
#print axioms base_mate_exclN
#print axioms jPresN
#print axioms deferConsN
#print axioms SchedE.complete
#print axioms matePlaced_of_addLikeN
#print axioms ReachN.exists_stepN
#print axioms reaches_full_of_placedN
#print axioms reaches_fullN
#print axioms blocked_of_fruitlessN
#print axioms collision_of_blockedN

/-! ### Explorers with exclusive accesses, the mate rule, run-dependent schedulers -/

#print axioms sched_nextRot
#print axioms nextRotC_eq
#print axioms withMatesC_eq
#print axioms exploreSchedE_spec_of_not_exhausted
#print axioms exploreSchedE_spec
#print axioms exploreSchedSCX_spec_of_not_exhausted
#print axioms exploreSchedMixX_spec_of_not_exhausted
#print axioms exploreSchedAllX_spec_of_not_exhausted
#print axioms lockSysX_completeN
#print axioms ExclWitness.XW4_rot_run
#print axioms ExclWitness.XW4_rot_incomplete
#print axioms nextOfH_eq
#print axioms SchedH.sched
#print axioms RunH.stepSeqN
#print axioms ReachN.runH
#print axioms RunH.reachN
#print axioms SchedH.sound
#print axioms SchedH.reported_mem_semE
#print axioms SchedH.optimality
#print axioms SchedH.complete
