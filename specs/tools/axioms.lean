/- The CI axiom gate: every load-bearing theorem of the verification
    must depend on NOTHING beyond Lean's three standard axioms
    (propext, Classical.choice, Quot.sound). A `sorry` inside any of
    these proofs surfaces here as sorryAx; `native_decide` in the
    corpus additionally refuses to evaluate sorry-tainted defs. This
    file prints one line per theorem; check.sh fails the gate unless
    every line is exactly the standard triple. -/
import Metalanguage.SubjectReduction
import Metalanguage.LoopFuel

-- lattice covariance
#print axioms tmovesV_trans
#print axioms meetAtom_cov
#print axioms meetTy_cov
#print axioms removeTy_cov
#print axioms removeTy_nil_cov
#print axioms complNormals_cov
#print axioms complHasThrow_cov
-- expression-summary covariance (the 53-arm induction)
#print axioms typeOfE_cov
-- loop and throw-transfer helpers
#print axioms boolBranchTC_specLe
#print axioms meetTy_le_left
#print axioms removeTy_le_left
-- the one-step machine covariance
#print axioms step1_cov
-- the specialization layer: verdict agreement + split covariance
#print axioms DecAgree_predDecide
#print axioms DecAgree_beq
#print axioms DecAgree_primDecide
#print axioms decAgree_of_pure_cover
#print axioms split1_cov
#print axioms splitP1_cov
-- the specLe relational layer (#8)
#print axioms specLe_flows_intro
#print axioms specLe_reject
#print axioms specLe_merge
#print axioms specLe_loop_join
#print axioms checkLoopBody_spec
#print axioms fold_specLe
-- the fork lift (#9)
#print axioms fork_specLe
-- the no-silent-falls invariant (56 arms)
-- the terminality-transfer layer (exit preservation)
#print axioms mergeTC_partial
#print axioms flatMap_falls_nil
-- the kRet arm and its tools (the capstone's first full consumer)
#print axioms checkSeq_kRet_elim
#print axioms checkSeq_specialize_partial
#print axioms frameOkUnder_elim
#print axioms SR_kRet
#print axioms SR_kMkList
#print axioms SR_kNewSlot
-- the SR arms proven so far
#print axioms SR_kIte
#print axioms SR_kPop
#print axioms SR_kSet
-- the for-each head: pop the list, materialize the stepper
-- SR_kForStart lives on main (PR #50); this stack predates the rebases
#print axioms SR_kEval_const
#print axioms SR_kEval_nat
#print axioms SR_kEval_nv
#print axioms SR_kEval_varNotPresent
#print axioms SR_kEval_isObject_nv
#print axioms SR_kEval_isNotObject_nv
#print axioms SR_kEval_isNotUndefined_nv
#print axioms SR_kEval_isU_nv
#print axioms SR_kEval_hasCall_nv
#print axioms SR_kEval_hasCtor_nv
#print axioms SR_kEval_isBoolVal_nv
#print axioms SR_kEval_isStrVal_nv
#print axioms SR_kEval_hasField_nv
#print axioms SR_kEval_isNullOrUnd_nv
#print axioms SR_kEval_isBoolVal_call_nv_fused
#print axioms SR_kEval_fused_step
#print axioms SR_kEval_isNull_nv
#print axioms SR_kEval_isNormalC_nv
#print axioms SR_kEval_isThrowC_nv
#print axioms SR_kEval_isCompletion_nv
#print axioms SR_kEval_isType_nv
#print axioms SR_kTest
#print axioms SR_kTestVar_pIsObj
#print axioms SR_kTestVar_shape
#print axioms SR_kTestVar_pIsU
#print axioms SR_kTestVar_pIsNull
#print axioms SR_kTestVar_pNullOrUnd
#print axioms SR_kTestVar_pIsTrue
#print axioms SR_kTestVar_pIsFalse
#print axioms SR_kTestVar_pIsStr
#print axioms SR_kTestVar_pIsType
#print axioms SR_kTestVar_pIsCompletion
#print axioms SR_kTestVar_pIsNormalC
#print axioms SR_kTestVar_pIsThrowC
#print axioms SR_kTestVar_plainBool
#print axioms SR_kTestVar_pHasCall
#print axioms SR_kTestVar_pHasCtor
#print axioms SR_kTestVar_pHasField
#print axioms SR_kTestVar_pPred_unknown
#print axioms SR_kTestVar_pPred_split
#print axioms SR_kTestVar_pPred_data
#print axioms SR_kTestVar_pPred_acc
#print axioms SR_kTestVar_pPred_callable
#print axioms SR_kUnwrap
#print axioms SR_kPrim1_pThrowC
#print axioms SR_kPrim1_pWrapC
#print axioms SR_kPrim1_bool
#print axioms SR_kIMeth_getPrototypeOf
#print axioms SR_kIMeth_badArity
-- the kCall bridge (registry-hit arm)
#print axioms popArgs_le_take
#print axioms runtime_args_le
#print axioms callee_frameChecks
#print axioms fstep_kCall_found
-- the loop-fuel sufficiency layer (the abstract stabilization theorem)
#print axioms genAtom_canon
#print axioms genTy_atoms_canon
#print axioms chain_exists
#print axioms no_late_new
#print axioms loopJoinEnv_grows
#print axioms loopJoinEnv_canon
#print axioms joinRound_no_late_new
#print axioms design_fuel_sufficient
#print axioms eraseDups_append_filter
#print axioms eraseDups_round_stable
#print axioms genAtom_cov
#print axioms genTy_cov
#print axioms tyCov_eraseDups
#print axioms falls_bindings_cov
#print axioms flatten_cov
#print axioms joinBinding_shape'
#print axioms joinBinding_out_fst
#print axioms loopJoinEnv_envCov
#print axioms tyCov_tyle
#print axioms tyLe_append
#print axioms tyLe_eraseDups
#print axioms genTy_tyle
#print axioms loopJoinEnv_envLe
#print axioms mem_option_eq
#print axioms mem_option_of_eq
#print axioms genTy_nonempty_ts
#print axioms exit_map_specLeR
#print axioms isSome_orElse
#print axioms join_pair_cover
#print axioms join_pair_preserved
#print axioms loopJoinEnv_envLe
#print axioms loopJoinEnv_const
#print axioms joinRound_iter_const
#print axioms joinRound_no_late_new'
-- the unbound | bound join coverage layer
#print axioms joinBinding_always
#print axioms tyCov_cons_head
#print axioms envCov_getD_cov
#print axioms loopJoinEnv_envCov
#print axioms tyLe_cons_head
#print axioms envCov_getD_tyle
#print axioms loopJoinEnv_envLe_le
#print axioms loopJoin_worldLeR
#print axioms loopJoinEnv_envLe_full
#print axioms loopJoin_worldLe
-- the iteration covariance (the compositional structure)
#print axioms specLeR_reject_left
#print axioms specLeR_falls_cov
#print axioms checkLoopIter_specLeR
-- the eta layer (the BodyEtaPreserved discharge)
#print axioms fallsCongr_append
#print axioms mergeTC_resCongr
#print axioms forkTC_congr
#print axioms step1_congr
#print axioms checkRepeatWhileCore_resCongr
#print axioms checkRepeatWhileAux_resCongr
#print axioms checkRepeatTestAux_resCongr
#print axioms boolBranchTC_resCongr
#print axioms checkSeq_resCongr
#print axioms join_round_closed
#print axioms envLe_trans
#print axioms joinRound_cov
#print axioms joinRound_covC
#print axioms iterRound_cov
#print axioms tmovesV_genAtom_fixed
#print axioms joinRound_above_fall
#print axioms split1_congr
#print axioms envStable_lookup_eq
#print axioms envLe_of_lookup_eq
#print axioms envCov_of_lookup_eq
#print axioms envStable_envLe
#print axioms envStable_envCov
#print axioms typeOfE_congr
#print axioms typesOf_congr
#print axioms checkSeq_falls_eta
#print axioms markDebt_falls_eta
#print axioms checkSeq_body_eta_preserved
#print axioms SR_kCall