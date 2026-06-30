import EvmYul.EVM.Semantics
import Batteries.Data.RBMap.Lemmas
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Correctness Property 1: Authorization tuple safety

This file follows the EIP-7702 authorization-list behavior.  It focuses only on
the state components changed by authorization tuple processing:

* recovered authorities added to `accessedAccounts`;
* authority code written or cleared by valid tuples;
* authority nonce incremented by valid tuples;
* the global refund counter updated by valid non-empty authority accounts;
* invalid tuples skipped while processing continues with the remaining list;
* repeated authorities using the last valid code occurrence.

It deliberately does not cover delegated execution, storage behavior, logs, or
rollback after transaction execution.
-/

namespace EvmYul
namespace EVM

private theorem code_allowed_not_rejected
  (acc : Account .EVM)
  (hCodeAllowed :
    ((acc.code == ByteArray.empty) || isDelegationDesignationCode acc.code) =
      true) :
  ¬ ((acc.code == ByteArray.empty) = false ∧
      isDelegationDesignationCode acc.code = false) := by
  intro hRejected
  rcases hRejected with ⟨hEmptyFalse, hDelegationFalse⟩
  have hCodeAllowedFalse :
      ((acc.code == ByteArray.empty) || isDelegationDesignationCode acc.code) =
        false := by
    simp [hEmptyFalse, hDelegationFalse]
  rw [hCodeAllowedFalse] at hCodeAllowed
  cases hCodeAllowed

private theorem bool_false_not_true {b : Bool} (h : b = false) :
  ¬ b = true := by
  intro htrue
  rw [h] at htrue
  cases htrue

private theorem AccountMap_find?_insert_of_ne
  (sigma : AccountMap .EVM)
  (inserted queried : AccountAddress)
  (acc : Account .EVM)
  (hNe : inserted ≠ queried) :
  (sigma.insert inserted acc).find? queried = sigma.find? queried := by
  exact Batteries.RBMap.find?_insert_of_ne
    (t := sigma)
    (k := inserted)
    (v := acc)
    (k' := queried)
    (by
      intro hCmp
      have hEq : queried = inserted := Std.compare_eq_iff_eq.mp hCmp
      exact hNe hEq.symm)

private theorem AccountMap_findD_insert_of_eq
  (sigma : AccountMap .EVM)
  (authority : AccountAddress)
  (acc : Account .EVM) :
  (sigma.insert authority acc).findD authority default = acc := by
  have hcmp : compare authority authority = Ordering.eq := by
    exact Std.ReflCmp.compare_self
  have hFind :
      (sigma.insert authority acc).find? authority = some acc := by
    exact Batteries.RBMap.find?_insert_of_eq
      (t := sigma) (k := authority) (v := acc) (k' := authority) hcmp
  simp [Batteries.RBMap.findD, hFind]

private theorem AccountMap_findD_insert_of_ne
  (sigma : AccountMap .EVM)
  (inserted queried : AccountAddress)
  (acc : Account .EVM)
  (hNe : inserted ≠ queried) :
  (sigma.insert inserted acc).findD queried default =
    sigma.findD queried default := by
  have hFind :=
    AccountMap_find?_insert_of_ne sigma inserted queried acc hNe
  simp [Batteries.RBMap.findD, hFind]

private theorem UInt256_add_assoc (a b c : UInt256) :
  (a + b) + c = a + (b + c) := by
  rcases a with ⟨aVal⟩
  rcases b with ⟨bVal⟩
  rcases c with ⟨cVal⟩
  change UInt256.mk ((aVal + bVal) + cVal) =
    UInt256.mk (aVal + (bVal + cVal))
  exact congrArg UInt256.mk (add_assoc aVal bVal cVal)

private theorem UInt256_add_zero_literal (a : UInt256) :
  a + (⟨0⟩ : UInt256) = a := by
  rcases a with ⟨aVal⟩
  change UInt256.mk (aVal + (0 : Fin UInt256.size)) = UInt256.mk aVal
  exact congrArg UInt256.mk (add_zero aVal)

/-- The fixed EIP-7702 authorization refund amount. -/
def authorizationRefundAmount : UInt256 :=
  EvmYul.UInt256.ofNat
    (GasConstants.PER_EMPTY_ACCOUNT_COST - GasConstants.PER_AUTH_BASE_COST)

/-- The EIP-7702 account-empty predicate used by the refund rule. -/
def isEmptyAuthorizationAccount (acc : Account .EVM) : Bool :=
  (acc.nonce == ⟨0⟩) && (acc.balance == ⟨0⟩) && (acc.code.size == 0)

/-- The refund contribution of one valid tuple's authority account. -/
def authorizationRefundContributionForAccount (acc : Account .EVM) : UInt256 :=
  if !isEmptyAuthorizationAccount acc then
    authorizationRefundAmount
  else
    ⟨0⟩

/--
The code written by a valid authorization tuple.

If the target address is zero, EIP-7702 clears the authority code.  Otherwise it
writes the delegation indicator `0xef0100 || address`.
-/
def authorizationNextCode (tuple : AuthorizationTuple) : ByteArray :=
  if tuple.address == default then
    ByteArray.empty
  else
    DELEGATION_MAGIC_BYTES.append tuple.address.toByteArray

/-- The substate obtained immediately after successful authority recovery. -/
def accessedAuthorizationSubstate
  (A : Substate)
  (authority : AccountAddress) :
  Substate :=
  { A with accessedAccounts := A.accessedAccounts.insert authority }

/--
The substate effect of a fully valid tuple: record authority access and apply
the refund rule.
-/
def validAuthorizationSubstate
  (A : Substate)
  (authority : AccountAddress)
  (acc : Account .EVM) :
  Substate :=
  let accessed := accessedAuthorizationSubstate A authority
  if !isEmptyAuthorizationAccount acc then
    { accessed with
      refundBalance := accessed.refundBalance + authorizationRefundAmount }
  else
    accessed

/--
The one-tuple authorization transition.  This names the head step of the
production `process_authorizations` function.  It is proof infrastructure:
`process_authorizations_singleton_eq_step` and
`head_tail_decomposition_for_authorization_lists` connect this named step back
to the actual recursive list function used by the transaction semantics.
-/
def processAuthorizationTuple
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256) :
  AccountMap .EVM × UInt256 × Substate :=
  if tuple.chainId != ⟨0⟩ && tuple.chainId != chainId then
    (sigma, g, A)
  else if tuple.nonce >= ⟨18446744073709551615⟩ then
    (sigma, g, A)
  else if fromByteArrayBigEndian tuple.s > secp256k1n / 2 then
    (sigma, g, A)
  else
    match recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s with
    | none =>
      (sigma, g, A)
    | some authority =>
      let acc := sigma.findD authority default
      let accessed := accessedAuthorizationSubstate A authority
      let codeIsAllowed := acc.code == .empty || isDelegationDesignationCode acc.code
      if !codeIsAllowed then
        (sigma, g, accessed)
      else if tuple.nonce != acc.nonce then
        (sigma, g, accessed)
      else
        let nextA := validAuthorizationSubstate A authority acc
        let nextSigma :=
          sigma.insert authority
            { acc with
              code := authorizationNextCode tuple
              nonce := acc.nonce + ⟨1⟩ }
        (nextSigma, g, nextA)

/-- Authority recovery after the pre-recovery checks. -/
def authorizationRecoveredAuthority
  (tuple : AuthorizationTuple)
  (chainId : UInt256) :
  Option AccountAddress :=
  if tuple.chainId != ⟨0⟩ && tuple.chainId != chainId then
    none
  else if tuple.nonce >= ⟨18446744073709551615⟩ then
    none
  else if fromByteArrayBigEndian tuple.s > secp256k1n / 2 then
    none
  else
    recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s

/-- The valid code effect contributed by one tuple in the current state. -/
structure ValidAuthorizationEffect where
  authority : AccountAddress
  beforeAccount : Account .EVM
  nextCode : ByteArray

/-- Classify one tuple as a fully valid authorization update, if it is valid. -/
def authorizationStepValidEffect
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (chainId : UInt256) :
  Option ValidAuthorizationEffect :=
  if tuple.chainId != ⟨0⟩ && tuple.chainId != chainId then
    none
  else if tuple.nonce >= ⟨18446744073709551615⟩ then
    none
  else if fromByteArrayBigEndian tuple.s > secp256k1n / 2 then
    none
  else
    match recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s with
    | none =>
      none
    | some authority =>
      let acc := sigma.findD authority default
      let codeIsAllowed := acc.code == .empty || isDelegationDesignationCode acc.code
      if !codeIsAllowed then
        none
      else if tuple.nonce != acc.nonce then
        none
      else
        some
          { authority := authority
            beforeAccount := acc
            nextCode := authorizationNextCode tuple }

/-- The recovered-authority summary for a whole authorization list. -/
def authorizationRecoveredAuthorities
  (auths : List AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256) :
  Batteries.RBSet AccountAddress compare :=
  match auths with
  | [] =>
    .empty
  | tuple :: rest =>
    let step := processAuthorizationTuple tuple sigma g A chainId
    -- `step` is the triple produced by the current tuple:
    -- `step.1` is the updated account map,
    -- `step.2.1` is the gas component, unchanged by authorization processing,
    -- `step.2.2` is the updated substate.
    let tail :=
      authorizationRecoveredAuthorities rest step.1 step.2.1 step.2.2 chainId
    match authorizationRecoveredAuthority tuple chainId with
    | some authority =>
      tail.insert authority
    | none =>
      tail

/-- The current tuple's refund contribution. -/
def authorizationStepRefundContribution
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (chainId : UInt256) :
  UInt256 :=
  if tuple.chainId != ⟨0⟩ && tuple.chainId != chainId then
    ⟨0⟩
  else if tuple.nonce >= ⟨18446744073709551615⟩ then
    ⟨0⟩
  else if fromByteArrayBigEndian tuple.s > secp256k1n / 2 then
    ⟨0⟩
  else
    match recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s with
    | none =>
      ⟨0⟩
    | some authority =>
      let acc := sigma.findD authority default
      let codeIsAllowed := acc.code == .empty || isDelegationDesignationCode acc.code
      if !codeIsAllowed then
        ⟨0⟩
      else if tuple.nonce != acc.nonce then
        ⟨0⟩
      else if !isEmptyAuthorizationAccount acc then
        authorizationRefundAmount
      else
        ⟨0⟩

/-- The accumulated refund contribution for a whole authorization list. -/
def authorizationRefundContribution
  (auths : List AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256) :
  UInt256 :=
  match auths with
  | [] =>
    ⟨0⟩
  | tuple :: rest =>
    let step := processAuthorizationTuple tuple sigma g A chainId
    authorizationStepRefundContribution tuple sigma chainId +
      authorizationRefundContribution rest step.1 step.2.1 step.2.2 chainId

/-- Count valid occurrences for one authority. -/
def authorizationValidCount
  (auths : List AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress) :
  Nat :=
  match auths with
  | [] =>
    0
  | tuple :: rest =>
    let step := processAuthorizationTuple tuple sigma g A chainId
    let current :=
      match authorizationStepValidEffect tuple sigma chainId with
      | some effect =>
        if effect.authority == authority then 1 else 0
      | none =>
        0
    current +
      authorizationValidCount rest step.1 step.2.1 step.2.2 chainId authority

/-- The current tuple's `UInt256` nonce increment for one authority. -/
def authorizationStepNonceIncrement
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (chainId : UInt256)
  (authority : AccountAddress) :
  UInt256 :=
  match authorizationStepValidEffect tuple sigma chainId with
  | some effect =>
    if effect.authority == authority then ⟨1⟩ else ⟨0⟩
  | none =>
    ⟨0⟩

/-- The accumulated `UInt256` nonce increment for one authority. -/
def authorizationNonceIncrement
  (auths : List AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress) :
  UInt256 :=
  match auths with
  | [] =>
    ⟨0⟩
  | tuple :: rest =>
    let step := processAuthorizationTuple tuple sigma g A chainId
    authorizationStepNonceIncrement tuple sigma chainId authority +
      authorizationNonceIncrement rest step.1 step.2.1 step.2.2 chainId authority

/-- The code selected by the last valid occurrence for one authority. -/
def authorizationLastValidCode
  (auths : List AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress) :
  Option ByteArray :=
  match auths with
  | [] =>
    none
  | tuple :: rest =>
    let step := processAuthorizationTuple tuple sigma g A chainId
    let current :=
      match authorizationStepValidEffect tuple sigma chainId with
      | some effect =>
        if effect.authority == authority then some effect.nextCode else none
      | none =>
        none
    match authorizationLastValidCode rest step.1 step.2.1 step.2.2 chainId authority with
    | some code =>
      some code
    | none =>
      current

private theorem process_authorizations_singleton_eq_step
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256) :
  process_authorizations [tuple] sigma g A chainId =
    processAuthorizationTuple tuple sigma g A chainId := by
  rfl

/-- Internal one-step refund rule used by Theorem 5 and the whole-list refund theorem. -/
private lemma valid_tuple_refund_update_core
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress)
  (acc : Account .EVM)
  (hAcc : sigma.findD authority default = acc)
  (hChain :
    ((tuple.chainId != ⟨0⟩) && (tuple.chainId != chainId)) = false)
  (hNonceBound :
    (tuple.nonce >= ⟨18446744073709551615⟩) = false)
  (hSBound :
    (fromByteArrayBigEndian tuple.s > secp256k1n / 2) = false)
  (hRecover :
    recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s =
      some authority)
  (hCodeAllowed :
    ((acc.code == .empty) || isDelegationDesignationCode acc.code) = true)
  (hNonceEq : (tuple.nonce != acc.nonce) = false) :
  (process_authorizations [tuple] sigma g A chainId).2.2.refundBalance =
    (validAuthorizationSubstate A authority acc).refundBalance := by
  have hCodeNotRejected := code_allowed_not_rejected acc hCodeAllowed
  have hNonceNotRejected := bool_false_not_true hNonceEq
  simp
    [ process_authorizations
    , validAuthorizationSubstate
    , accessedAuthorizationSubstate
    , authorizationRefundAmount
    , isEmptyAuthorizationAccount
    , hChain
    , hNonceBound
    , hSBound
    , hRecover
    , hAcc
    , hCodeNotRejected
    , hNonceNotRejected
    ]

/-- Lemma 2: nonempty lists process the head tuple, then the tail. -/
lemma head_tail_decomposition_for_authorization_lists
  (tuple : AuthorizationTuple)
  (rest : List AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256) :
  process_authorizations (tuple :: rest) sigma g A chainId =
    let step := processAuthorizationTuple tuple sigma g A chainId
    process_authorizations rest step.1 step.2.1 step.2.2 chainId := by
  simp
    [ process_authorizations
    , processAuthorizationTuple
    , validAuthorizationSubstate
    , accessedAuthorizationSubstate
    , authorizationRefundAmount
    , isEmptyAuthorizationAccount
    , authorizationNextCode
    ]
  repeat first | split | simp_all

/-- Theorem 1: complete authorization effect for a valid nonzero target. -/
theorem valid_tuple_nonzero_authorization_effects
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress)
  (acc : Account .EVM)
  (hAcc : sigma.findD authority default = acc)
  (hChain :
    ((tuple.chainId != ⟨0⟩) && (tuple.chainId != chainId)) = false)
  (hNonceBound :
    (tuple.nonce >= ⟨18446744073709551615⟩) = false)
  (hSBound :
    (fromByteArrayBigEndian tuple.s > secp256k1n / 2) = false)
  (hRecover :
    recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s =
      some authority)
  (hCodeAllowed :
    ((acc.code == .empty) || isDelegationDesignationCode acc.code) = true)
  (hNonceEq : (tuple.nonce != acc.nonce) = false)
  (hNonzeroTarget : (tuple.address == default) = false) :
  process_authorizations [tuple] sigma g A chainId =
    ( sigma.insert authority
        { acc with
          code := DELEGATION_MAGIC_BYTES.append tuple.address.toByteArray
          nonce := acc.nonce + ⟨1⟩ }
    , g
    , validAuthorizationSubstate A authority acc
    ) := by
  have hTargetNe : tuple.address ≠ default :=
    (beq_eq_false_iff_ne).1 hNonzeroTarget
  have hTargetNeZero : tuple.address ≠ 0 := by
    simpa using hTargetNe
  have hCodeNotRejected := code_allowed_not_rejected acc hCodeAllowed
  have hNonceNotRejected := bool_false_not_true hNonceEq
  simp
    [ process_authorizations        -- EIP-7702 behavior steps 1-9
    , validAuthorizationSubstate    -- steps 4 and 7: access + refund
    , accessedAuthorizationSubstate -- step 4: add authority to accessed addresses
    , authorizationRefundAmount     -- step 7: PER_EMPTY_ACCOUNT_COST - PER_AUTH_BASE_COST
    , isEmptyAuthorizationAccount   -- step 7 condition: refund only if non-empty
    , hChain                        -- step 1 passes: chain id is zero or current chain
    , hNonceBound                   -- step 2 passes: nonce is below 2^64 - 1
    , hSBound                       -- step 3 passes: s is in the EIP-2 lower half
    , hRecover                      -- step 3 succeeds: ecrecover returns authority
    , hAcc                          -- account read for steps 5-9 is the named acc
    , hCodeNotRejected              -- step 5 passes: code is empty or delegated
    , hNonceNotRejected             -- step 6 passes: authority nonce matches tuple nonce
    , hTargetNeZero                 -- step 8 nonzero branch: write delegation indicator
    ]

/-- Theorem 2: complete authorization effect for a valid zero target. -/
theorem valid_tuple_zero_address_authorization_effects
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress)
  (acc : Account .EVM)
  (hAcc : sigma.findD authority default = acc)
  (hChain :
    ((tuple.chainId != ⟨0⟩) && (tuple.chainId != chainId)) = false)
  (hNonceBound :
    (tuple.nonce >= ⟨18446744073709551615⟩) = false)
  (hSBound :
    (fromByteArrayBigEndian tuple.s > secp256k1n / 2) = false)
  (hRecover :
    recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s =
      some authority)
  (hCodeAllowed :
    ((acc.code == .empty) || isDelegationDesignationCode acc.code) = true)
  (hNonceEq : (tuple.nonce != acc.nonce) = false)
  (hZeroTarget : (tuple.address == default) = true) :
  process_authorizations [tuple] sigma g A chainId =
    ( sigma.insert authority
        { acc with
          code := ByteArray.empty
          nonce := acc.nonce + ⟨1⟩ }
    , g
    , validAuthorizationSubstate A authority acc
    ) := by
  have hTargetEq : tuple.address = default :=
    (beq_iff_eq).1 hZeroTarget
  have hTargetEqZero : tuple.address = 0 := by
    simpa using hTargetEq
  have hCodeNotRejected := code_allowed_not_rejected acc hCodeAllowed
  have hNonceNotRejected := bool_false_not_true hNonceEq
  simp
    [ process_authorizations
    , validAuthorizationSubstate
    , accessedAuthorizationSubstate
    , authorizationRefundAmount
    , isEmptyAuthorizationAccount
    , hChain
    , hNonceBound
    , hSBound
    , hRecover
    , hAcc
    , hCodeNotRejected
    , hNonceNotRejected
    , hTargetEqZero
    ]

/--
Evidence that one tuple fails at an EIP-7702 authorization-check point, together
with the exact partial result permitted by the specification.

The first four constructors are pre-recovery failures and have no authorization
effect.  The last two constructors occur after successful recovery, so the
recovered authority is already recorded as accessed, but the authority account
is not updated.
-/
inductive AuthorizationFailureResult
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256) :
  AccountMap .EVM × UInt256 × Substate -> Prop where
  | invalidChainId
      (hBadChain :
        ((tuple.chainId != ⟨0⟩) && (tuple.chainId != chainId)) = true) :
      AuthorizationFailureResult tuple sigma g A chainId (sigma, g, A)
  | invalidNonceBound
      (hChain :
        ((tuple.chainId != ⟨0⟩) && (tuple.chainId != chainId)) = false)
      (hBadNonceBound :
        (tuple.nonce >= ⟨18446744073709551615⟩) = true) :
      AuthorizationFailureResult tuple sigma g A chainId (sigma, g, A)
  | invalidSValue
      (hChain :
        ((tuple.chainId != ⟨0⟩) && (tuple.chainId != chainId)) = false)
      (hNonceBound :
        (tuple.nonce >= ⟨18446744073709551615⟩) = false)
      (hBadS :
        (fromByteArrayBigEndian tuple.s > secp256k1n / 2) = true) :
      AuthorizationFailureResult tuple sigma g A chainId (sigma, g, A)
  | failedRecovery
      (hChain :
        ((tuple.chainId != ⟨0⟩) && (tuple.chainId != chainId)) = false)
      (hNonceBound :
        (tuple.nonce >= ⟨18446744073709551615⟩) = false)
      (hSBound :
        (fromByteArrayBigEndian tuple.s > secp256k1n / 2) = false)
      (hRecover :
        recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s =
          none) :
      AuthorizationFailureResult tuple sigma g A chainId (sigma, g, A)
  | disallowedAuthorityCode
      (authority : AccountAddress)
      (acc : Account .EVM)
      (hAcc : sigma.findD authority default = acc)
      (hChain :
        ((tuple.chainId != ⟨0⟩) && (tuple.chainId != chainId)) = false)
      (hNonceBound :
        (tuple.nonce >= ⟨18446744073709551615⟩) = false)
      (hSBound :
        (fromByteArrayBigEndian tuple.s > secp256k1n / 2) = false)
      (hRecover :
        recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s =
          some authority)
      (hCodeRejected :
        ((acc.code == .empty) || isDelegationDesignationCode acc.code) = false) :
      AuthorizationFailureResult tuple sigma g A chainId
        (sigma, g, accessedAuthorizationSubstate A authority)
  | authorityNonceMismatch
      (authority : AccountAddress)
      (acc : Account .EVM)
      (hAcc : sigma.findD authority default = acc)
      (hChain :
        ((tuple.chainId != ⟨0⟩) && (tuple.chainId != chainId)) = false)
      (hNonceBound :
        (tuple.nonce >= ⟨18446744073709551615⟩) = false)
      (hSBound :
        (fromByteArrayBigEndian tuple.s > secp256k1n / 2) = false)
      (hRecover :
        recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s =
          some authority)
      (hCodeAllowed :
        ((acc.code == .empty) || isDelegationDesignationCode acc.code) = true)
      (hNonceMismatch : (tuple.nonce != acc.nonce) = true) :
      AuthorizationFailureResult tuple sigma g A chainId
        (sigma, g, accessedAuthorizationSubstate A authority)

/-- Theorem 3: any EIP-7702 authorization-check failure has only its permitted partial effect. -/
theorem invalid_tuple_skips_account_update_and_continues
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (result : AccountMap .EVM × UInt256 × Substate)
  (hFailure :
    AuthorizationFailureResult tuple sigma g A chainId result) :
  process_authorizations [tuple] sigma g A chainId = result := by
  cases hFailure with
  | invalidChainId hBadChain =>
      simp [process_authorizations, hBadChain]
  | invalidNonceBound hChain hBadNonceBound =>
      simp [process_authorizations, hChain, hBadNonceBound]
  | invalidSValue hChain hNonceBound hBadS =>
      simp [process_authorizations, hChain, hNonceBound, hBadS]
  | failedRecovery hChain hNonceBound hSBound hRecover =>
      simp [process_authorizations, hChain, hNonceBound, hSBound, hRecover]
  | disallowedAuthorityCode authority acc hAcc hChain hNonceBound hSBound
      hRecover hCodeRejected =>
      simp
        [ process_authorizations
        , accessedAuthorizationSubstate
        , hChain
        , hNonceBound
        , hSBound
        , hRecover
        , hAcc
        , hCodeRejected
        ]
  | authorityNonceMismatch authority acc hAcc hChain hNonceBound hSBound
      hRecover hCodeAllowed hNonceMismatch =>
      simp
        [ process_authorizations
        , accessedAuthorizationSubstate
        , hChain
        , hNonceBound
        , hSBound
        , hRecover
        , hAcc
        , hCodeAllowed
        , hNonceMismatch
        ]

/-- Supporting lemma: successful recovery records the recovered authority as accessed. -/
lemma successful_recovery_records_authority_access
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress)
  (hChain :
    ((tuple.chainId != ⟨0⟩) && (tuple.chainId != chainId)) = false)
  (hNonceBound :
    (tuple.nonce >= ⟨18446744073709551615⟩) = false)
  (hSBound :
    (fromByteArrayBigEndian tuple.s > secp256k1n / 2) = false)
  (hRecover :
    recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s =
      some authority) :
  authority ∈
    (processAuthorizationTuple tuple sigma g A chainId).2.2.accessedAccounts := by
  simp
    [ processAuthorizationTuple
    , accessedAuthorizationSubstate
    , validAuthorizationSubstate
    , hChain
    , hNonceBound
    , hSBound
    , hRecover
    ]
  repeat first
    | split
    | simp [Batteries.RBSet.mem_insert_self]

/-- Supporting lemma: a valid tuple updates the refund counter by the authorization refund rule. -/
lemma valid_tuple_refund_update
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress)
  (acc : Account .EVM)
  (hAcc : sigma.findD authority default = acc)
  (hChain :
    ((tuple.chainId != ⟨0⟩) && (tuple.chainId != chainId)) = false)
  (hNonceBound :
    (tuple.nonce >= ⟨18446744073709551615⟩) = false)
  (hSBound :
    (fromByteArrayBigEndian tuple.s > secp256k1n / 2) = false)
  (hRecover :
    recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s =
      some authority)
  (hCodeAllowed :
    ((acc.code == .empty) || isDelegationDesignationCode acc.code) = true)
  (hNonceEq : (tuple.nonce != acc.nonce) = false) :
  (process_authorizations [tuple] sigma g A chainId).2.2.refundBalance =
    A.refundBalance + authorizationRefundContributionForAccount acc := by
  have hCore := valid_tuple_refund_update_core
    tuple sigma g A chainId authority acc hAcc hChain hNonceBound hSBound
    hRecover hCodeAllowed hNonceEq
  rw [hCore]
  cases hEmpty : isEmptyAuthorizationAccount acc <;>
    simp
      [ validAuthorizationSubstate
      , accessedAuthorizationSubstate
      , authorizationRefundContributionForAccount
      , hEmpty
      , UInt256_add_zero_literal
      ]

/-- Supporting lemma: valid nonzero target writes delegation code. -/
lemma valid_tuple_nonzero_writes_delegation_code
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress)
  (acc : Account .EVM)
  (hAcc : sigma.findD authority default = acc)
  (hChain :
    ((tuple.chainId != ⟨0⟩) && (tuple.chainId != chainId)) = false)
  (hNonceBound :
    (tuple.nonce >= ⟨18446744073709551615⟩) = false)
  (hSBound :
    (fromByteArrayBigEndian tuple.s > secp256k1n / 2) = false)
  (hRecover :
    recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s =
      some authority)
  (hCodeAllowed :
    ((acc.code == .empty) || isDelegationDesignationCode acc.code) = true)
  (hNonceEq : (tuple.nonce != acc.nonce) = false)
  (hNonzeroTarget : (tuple.address == default) = false) :
  ∃ updatedAcc,
    (process_authorizations [tuple] sigma g A chainId).1.find? authority =
      some updatedAcc ∧
    updatedAcc.code = DELEGATION_MAGIC_BYTES.append tuple.address.toByteArray := by
  rw [valid_tuple_nonzero_authorization_effects
    tuple sigma g A chainId authority acc hAcc hChain hNonceBound hSBound
    hRecover hCodeAllowed hNonceEq hNonzeroTarget]
  let updatedAcc : Account .EVM :=
    { acc with
      code := DELEGATION_MAGIC_BYTES.append tuple.address.toByteArray
      nonce := acc.nonce + ⟨1⟩ }
  refine ⟨updatedAcc, ?_, rfl⟩
  have hcmp : compare authority authority = Ordering.eq := by
    exact Std.ReflCmp.compare_self
  exact Batteries.RBMap.find?_insert_of_eq
    (t := sigma) (k := authority) (v := updatedAcc) (k' := authority) hcmp

/-- Supporting lemma: valid zero target clears code. -/
lemma valid_tuple_zero_address_clears_code
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress)
  (acc : Account .EVM)
  (hAcc : sigma.findD authority default = acc)
  (hChain :
    ((tuple.chainId != ⟨0⟩) && (tuple.chainId != chainId)) = false)
  (hNonceBound :
    (tuple.nonce >= ⟨18446744073709551615⟩) = false)
  (hSBound :
    (fromByteArrayBigEndian tuple.s > secp256k1n / 2) = false)
  (hRecover :
    recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s =
      some authority)
  (hCodeAllowed :
    ((acc.code == .empty) || isDelegationDesignationCode acc.code) = true)
  (hNonceEq : (tuple.nonce != acc.nonce) = false)
  (hZeroTarget : (tuple.address == default) = true) :
  ∃ updatedAcc,
    (process_authorizations [tuple] sigma g A chainId).1.find? authority =
      some updatedAcc ∧
    updatedAcc.code = ByteArray.empty := by
  rw [valid_tuple_zero_address_authorization_effects
    tuple sigma g A chainId authority acc hAcc hChain hNonceBound hSBound
    hRecover hCodeAllowed hNonceEq hZeroTarget]
  let updatedAcc : Account .EVM :=
    { acc with code := ByteArray.empty, nonce := acc.nonce + ⟨1⟩ }
  refine ⟨updatedAcc, ?_, rfl⟩
  have hcmp : compare authority authority = Ordering.eq := by
    exact Std.ReflCmp.compare_self
  exact Batteries.RBMap.find?_insert_of_eq
    (t := sigma) (k := authority) (v := updatedAcc) (k' := authority) hcmp

/-- Supporting lemma: any valid tuple increments the authority nonce by one. -/
lemma valid_tuple_increments_authority_nonce
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress)
  (acc : Account .EVM)
  (hAcc : sigma.findD authority default = acc)
  (hChain :
    ((tuple.chainId != ⟨0⟩) && (tuple.chainId != chainId)) = false)
  (hNonceBound :
    (tuple.nonce >= ⟨18446744073709551615⟩) = false)
  (hSBound :
    (fromByteArrayBigEndian tuple.s > secp256k1n / 2) = false)
  (hRecover :
    recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s =
      some authority)
  (hCodeAllowed :
    ((acc.code == .empty) || isDelegationDesignationCode acc.code) = true)
  (hNonceEq : (tuple.nonce != acc.nonce) = false) :
  ∃ updatedAcc,
    (process_authorizations [tuple] sigma g A chainId).1.find? authority =
      some updatedAcc ∧
    updatedAcc.nonce = acc.nonce + ⟨1⟩ := by
  by_cases hZeroTarget : (tuple.address == default) = true
  · rw [valid_tuple_zero_address_authorization_effects
      tuple sigma g A chainId authority acc hAcc hChain hNonceBound hSBound
      hRecover hCodeAllowed hNonceEq hZeroTarget]
    let updatedAcc : Account .EVM :=
      { acc with code := ByteArray.empty, nonce := acc.nonce + ⟨1⟩ }
    refine ⟨updatedAcc, ?_, rfl⟩
    have hcmp : compare authority authority = Ordering.eq := by
      exact Std.ReflCmp.compare_self
    exact Batteries.RBMap.find?_insert_of_eq
      (t := sigma) (k := authority) (v := updatedAcc) (k' := authority) hcmp
  · have hNonzeroTarget : (tuple.address == default) = false := by
      cases hTarget : (tuple.address == default)
      · rfl
      · exact False.elim (hZeroTarget hTarget)
    rw [valid_tuple_nonzero_authorization_effects
      tuple sigma g A chainId authority acc hAcc hChain hNonceBound hSBound
      hRecover hCodeAllowed hNonceEq hNonzeroTarget]
    let updatedAcc : Account .EVM :=
      { acc with
        code := DELEGATION_MAGIC_BYTES.append tuple.address.toByteArray
        nonce := acc.nonce + ⟨1⟩ }
    refine ⟨updatedAcc, ?_, rfl⟩
    have hcmp : compare authority authority = Ordering.eq := by
      exact Std.ReflCmp.compare_self
    exact Batteries.RBMap.find?_insert_of_eq
      (t := sigma) (k := authority) (v := updatedAcc) (k' := authority) hcmp

/-- Auxiliary base case: an empty authorization list has no effect. -/
lemma empty_authorization_list_has_no_effect
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256) :
  process_authorizations [] sigma g A chainId = (sigma, g, A) := by
  rfl

private theorem processAuthorizationTuple_preserves_accessed_account
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress)
  (hAccess : authority ∈ A.accessedAccounts) :
  authority ∈
    (processAuthorizationTuple tuple sigma g A chainId).2.2.accessedAccounts := by
  simp
    [ processAuthorizationTuple
    , accessedAuthorizationSubstate
    , validAuthorizationSubstate
    ]
  repeat first
    | split
    | simp_all [Batteries.RBSet.mem_insert_of_mem]

private theorem process_authorizations_preserves_accessed_account
  (auths : List AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress)
  (hAccess : authority ∈ A.accessedAccounts) :
  authority ∈
    (process_authorizations auths sigma g A chainId).2.2.accessedAccounts := by
  induction auths generalizing sigma g A with
  | nil =>
      simpa [process_authorizations] using hAccess
  | cons tuple rest ih =>
      rw [head_tail_decomposition_for_authorization_lists]
      let step := processAuthorizationTuple tuple sigma g A chainId
      exact ih step.1 step.2.1 step.2.2
        (processAuthorizationTuple_preserves_accessed_account
          tuple sigma g A chainId authority hAccess)

private theorem processAuthorizationTuple_records_recovered_authority
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress)
  (hRecovered :
    authorizationRecoveredAuthority tuple chainId = some authority) :
  authority ∈
    (processAuthorizationTuple tuple sigma g A chainId).2.2.accessedAccounts := by
  unfold authorizationRecoveredAuthority at hRecovered
  unfold processAuthorizationTuple
  by_cases hChain :
      (tuple.chainId != ⟨0⟩ && tuple.chainId != chainId) = true
  · simp [hChain] at hRecovered
  · simp [hChain] at hRecovered ⊢
    by_cases hNonceBound :
        tuple.nonce >= ⟨18446744073709551615⟩
    · simp [hNonceBound] at hRecovered
    · simp [hNonceBound] at hRecovered ⊢
      by_cases hSBound :
          fromByteArrayBigEndian tuple.s > secp256k1n / 2
      · have hContradiction : False := by
          omega
        exact False.elim hContradiction
      · simp [hSBound] at hRecovered ⊢
        cases hRecover :
            recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s with
        | none =>
            simp [hRecover] at hRecovered
        | some currentAuthority =>
            simp [hRecover] at hRecovered ⊢
            have hEq : currentAuthority = authority := hRecovered.2
            subst authority
            repeat first
              | split
              | simp
                  [ accessedAuthorizationSubstate
                  , validAuthorizationSubstate
                  , Batteries.RBSet.mem_insert_self
                  ]

private theorem processAuthorizationTuple_refundBalance
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256) :
  (processAuthorizationTuple tuple sigma g A chainId).2.2.refundBalance =
    A.refundBalance +
      authorizationStepRefundContribution tuple sigma chainId := by
  simp
    [ processAuthorizationTuple
    , authorizationStepRefundContribution
    , validAuthorizationSubstate
    , accessedAuthorizationSubstate
    , authorizationRefundAmount
    , isEmptyAuthorizationAccount
    ]
  repeat first
    | split
    | simp_all [UInt256_add_zero_literal]

private theorem processAuthorizationTuple_nonce
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress) :
  ((processAuthorizationTuple tuple sigma g A chainId).1.findD
      authority default).nonce =
    (sigma.findD authority default).nonce +
      authorizationStepNonceIncrement tuple sigma chainId authority := by
  unfold processAuthorizationTuple
  unfold authorizationStepNonceIncrement
  unfold authorizationStepValidEffect
  by_cases hChain :
      (tuple.chainId != ⟨0⟩ && tuple.chainId != chainId) = true
  · simp [hChain, UInt256_add_zero_literal]
  · simp [hChain]
    by_cases hNonceBound :
        tuple.nonce >= ⟨18446744073709551615⟩
    · simp [hNonceBound, UInt256_add_zero_literal]
    · simp [hNonceBound]
      by_cases hSBound :
          fromByteArrayBigEndian tuple.s > secp256k1n / 2
      · simp [hSBound, UInt256_add_zero_literal]
      · simp [hSBound]
        cases hRecover :
            recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s with
        | none =>
            simp [UInt256_add_zero_literal]
        | some currentAuthority =>
            simp
            let beforeAcc := sigma.findD currentAuthority default
            let codeIsAllowed :=
              beforeAcc.code == .empty ||
                isDelegationDesignationCode beforeAcc.code
            by_cases hCodeRejected : (!codeIsAllowed) = true
            · have hRejected :
                  (beforeAcc.code == ByteArray.empty) = false ∧
                    isDelegationDesignationCode beforeAcc.code = false := by
                simpa [codeIsAllowed] using hCodeRejected
              simp [beforeAcc, hRejected, UInt256_add_zero_literal]
            · have hNotRejected :
                  ¬ ((beforeAcc.code == ByteArray.empty) = false ∧
                    isDelegationDesignationCode beforeAcc.code = false) := by
                simpa [codeIsAllowed] using hCodeRejected
              simp [beforeAcc, hNotRejected]
              by_cases hNonceMismatch : (tuple.nonce != beforeAcc.nonce) = true
              · simp [beforeAcc, hNonceMismatch, UInt256_add_zero_literal]
              · simp [beforeAcc, hNonceMismatch]
                by_cases hSame : (currentAuthority == authority) = true
                · have hEq : currentAuthority = authority := by
                    exact (beq_iff_eq).1 hSame
                  let updatedAcc : Account .EVM :=
                    { beforeAcc with
                      code := authorizationNextCode tuple
                      nonce := beforeAcc.nonce + ⟨1⟩ }
                  have hFindD :
                      (sigma.insert currentAuthority updatedAcc).findD
                          authority default =
                        updatedAcc := by
                    simpa [hEq] using
                      AccountMap_findD_insert_of_eq
                        sigma currentAuthority updatedAcc
                  simpa [hEq, updatedAcc, beforeAcc] using
                    congrArg (fun acc : Account .EVM => acc.nonce) hFindD
                · have hNe : currentAuthority ≠ authority := by
                    intro hEq
                    apply hSame
                    simp [hEq]
                  let updatedAcc : Account .EVM :=
                    { beforeAcc with
                      code := authorizationNextCode tuple
                      nonce := beforeAcc.nonce + ⟨1⟩ }
                  have hFindD :
                      (sigma.insert currentAuthority updatedAcc).findD
                          authority default =
                        sigma.findD authority default :=
                    AccountMap_findD_insert_of_ne
                      sigma currentAuthority authority updatedAcc hNe
                  simpa [hNe, UInt256_add_zero_literal, updatedAcc, beforeAcc] using
                    congrArg (fun acc : Account .EVM => acc.nonce) hFindD

private theorem processAuthorizationTuple_preserves_find_of_no_valid_code
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress)
  (hCurrent :
    (match authorizationStepValidEffect tuple sigma chainId with
    | some effect =>
      if effect.authority == authority then some effect.nextCode else none
    | none =>
      none) = none) :
  (processAuthorizationTuple tuple sigma g A chainId).1.find? authority =
    sigma.find? authority := by
  unfold authorizationStepValidEffect at hCurrent
  unfold processAuthorizationTuple
  by_cases hChain :
      (tuple.chainId != ⟨0⟩ && tuple.chainId != chainId) = true
  · simp [hChain]
  · simp [hChain] at hCurrent ⊢
    by_cases hNonceBound :
        tuple.nonce >= ⟨18446744073709551615⟩
    · simp [hNonceBound]
    · simp [hNonceBound] at hCurrent ⊢
      by_cases hSBound :
          fromByteArrayBigEndian tuple.s > secp256k1n / 2
      · simp [hSBound]
      · simp [hSBound] at hCurrent ⊢
        cases hRecover :
            recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s with
        | none =>
            simp
        | some currentAuthority =>
            simp [hRecover] at hCurrent ⊢
            let acc := sigma.findD currentAuthority default
            let codeIsAllowed :=
              acc.code == .empty || isDelegationDesignationCode acc.code
            by_cases hCodeRejected : (!codeIsAllowed) = true
            · have hRejected :
                  (acc.code == ByteArray.empty) = false ∧
                    isDelegationDesignationCode acc.code = false := by
                simpa [codeIsAllowed] using hCodeRejected
              simp [acc, hRejected]
            · have hNotRejected :
                  ¬ ((acc.code == ByteArray.empty) = false ∧
                    isDelegationDesignationCode acc.code = false) := by
                simpa [codeIsAllowed] using hCodeRejected
              simp [acc, hNotRejected] at hCurrent ⊢
              by_cases hNonceMismatch : (tuple.nonce != acc.nonce) = true
              · simp [acc, hNonceMismatch]
              · simp [acc, hNonceMismatch] at hCurrent ⊢
                by_cases hSame : (currentAuthority == authority) = true
                · have hEq : currentAuthority = authority := by
                    exact (beq_iff_eq).1 hSame
                  simp [hEq] at hCurrent
                · have hNe : currentAuthority ≠ authority := by
                    intro hEq
                    apply hSame
                    simp [hEq]
                  apply AccountMap_find?_insert_of_ne
                  exact hNe

private theorem processAuthorizationTuple_records_valid_effect_code
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (effect : ValidAuthorizationEffect)
  (hEffect :
    authorizationStepValidEffect tuple sigma chainId = some effect) :
  ∃ acc,
    (processAuthorizationTuple tuple sigma g A chainId).1.find?
        effect.authority = some acc ∧
      acc.code = effect.nextCode := by
  unfold authorizationStepValidEffect at hEffect
  unfold processAuthorizationTuple
  by_cases hChain :
      (tuple.chainId != ⟨0⟩ && tuple.chainId != chainId) = true
  · simp [hChain] at hEffect
  · simp [hChain] at hEffect ⊢
    by_cases hNonceBound :
        tuple.nonce >= ⟨18446744073709551615⟩
    · simp [hNonceBound] at hEffect
    · simp [hNonceBound] at hEffect ⊢
      by_cases hSBound :
          fromByteArrayBigEndian tuple.s > secp256k1n / 2
      · exfalso
        omega
      · simp [hSBound] at hEffect ⊢
        cases hRecover :
            recover_authority (compute_auth_hash tuple) tuple.yParity tuple.r tuple.s with
        | none =>
            simp [hRecover] at hEffect
        | some currentAuthority =>
            simp [hRecover] at hEffect ⊢
            let beforeAcc := sigma.findD currentAuthority default
            let codeIsAllowed :=
              beforeAcc.code == .empty ||
                isDelegationDesignationCode beforeAcc.code
            by_cases hCodeRejected : (!codeIsAllowed) = true
            · have hRejected :
                  (beforeAcc.code == ByteArray.empty) = false ∧
                    isDelegationDesignationCode beforeAcc.code = false := by
                simpa [codeIsAllowed] using hCodeRejected
              simp [beforeAcc, hRejected] at hEffect
            · have hNotRejected :
                  ¬ ((beforeAcc.code == ByteArray.empty) = false ∧
                    isDelegationDesignationCode beforeAcc.code = false) := by
                simpa [codeIsAllowed] using hCodeRejected
              simp [beforeAcc, hNotRejected] at hEffect ⊢
              by_cases hNonceMismatch : (tuple.nonce != beforeAcc.nonce) = true
              · simp [beforeAcc, hNonceMismatch] at hEffect
              · simp [beforeAcc, hNonceMismatch] at hEffect ⊢
                rcases hEffect with ⟨_, hEffect⟩
                rcases hEffect with ⟨_, hEffectEq⟩
                cases hEffectEq
                let updatedAcc : Account .EVM :=
                  { beforeAcc with
                    code := authorizationNextCode tuple
                    nonce := beforeAcc.nonce + ⟨1⟩ }
                refine ⟨updatedAcc, ?_, ?_⟩
                · have hcmp : compare currentAuthority currentAuthority = Ordering.eq := by
                    exact Std.ReflCmp.compare_self
                  have hInsert :
                      (sigma.insert currentAuthority updatedAcc).find?
                          currentAuthority = some updatedAcc := by
                    exact Batteries.RBMap.find?_insert_of_eq
                      (t := sigma)
                      (k := currentAuthority)
                      (v := updatedAcc)
                      (k' := currentAuthority)
                      hcmp
                  simpa [updatedAcc, authorizationNextCode, beforeAcc] using hInsert
                · simp [updatedAcc]

private theorem no_last_valid_code_preserves_find
  (auths : List AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress)
  (hNoLast :
    authorizationLastValidCode auths sigma g A chainId authority = none) :
  (process_authorizations auths sigma g A chainId).1.find? authority =
    sigma.find? authority := by
  induction auths generalizing sigma g A with
  | nil =>
      simp [process_authorizations]
  | cons tuple rest ih =>
      rw [head_tail_decomposition_for_authorization_lists]
      let step := processAuthorizationTuple tuple sigma g A chainId
      simp [authorizationLastValidCode] at hNoLast
      cases hTail :
          authorizationLastValidCode rest step.1 step.2.1 step.2.2
            chainId authority with
      | none =>
          simp [hTail, step] at hNoLast
          have hNoLastBool :
              (match authorizationStepValidEffect tuple sigma chainId with
              | some effect =>
                if effect.authority == authority then some effect.nextCode else none
              | none =>
                none) = none := by
            simpa [beq_iff_eq] using hNoLast
          have hStepPreserve :=
            processAuthorizationTuple_preserves_find_of_no_valid_code
              tuple sigma g A chainId authority hNoLastBool
          have hTailPreserve :=
            ih step.1 step.2.1 step.2.2 hTail
          rw [hTailPreserve]
          exact hStepPreserve
      | some laterCode =>
          simp [hTail, step] at hNoLast

/-- Theorem 4: every recovered authority is accessed in the final substate. -/
theorem whole_list_accessed_authority_property
  (auths : List AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress)
  (hRecovered :
    authority ∈ authorizationRecoveredAuthorities auths sigma g A chainId) :
  authority ∈
    (process_authorizations auths sigma g A chainId).2.2.accessedAccounts := by
  induction auths generalizing sigma g A with
  | nil =>
      -- Case 1: the list is empty, so no authority can be recovered.
      have hList :=
        (Batteries.RBSet.mem_iff_mem_toList).1 hRecovered
      simp [authorizationRecoveredAuthorities] at hList
  | cons tuple rest ih =>
      rw [head_tail_decomposition_for_authorization_lists]
      let step := processAuthorizationTuple tuple sigma g A chainId
      simp [authorizationRecoveredAuthorities] at hRecovered
      cases hAuth : authorizationRecoveredAuthority tuple chainId with
      | none =>
          -- Case 2: the current tuple recovers no authority, so the chosen
          -- authority must be recovered from the rest of the list.
          simp [hAuth] at hRecovered
          exact ih step.1 step.2.1 step.2.2 hRecovered
      | some currentAuthority =>
          simp [hAuth, Batteries.RBSet.mem_insert] at hRecovered
          rcases hRecovered with hTail | hCurrent
          · -- Case 3: the current tuple recovers some authority, but the
            -- chosen authority is recovered later in the rest of the list.
            exact ih step.1 step.2.1 step.2.2 hTail
          · have hCurrentAccess :
                currentAuthority ∈ step.2.2.accessedAccounts := by
              -- Case 4: the current tuple recovers the chosen authority.
              -- The one-tuple lemma records it in accessedAccounts immediately.
              unfold step
              exact processAuthorizationTuple_records_recovered_authority
                tuple sigma g A chainId currentAuthority hAuth
            have hAuthorityAccess :
                authority ∈ step.2.2.accessedAccounts := by
              -- `hCurrent` identifies the theorem's authority with the
              -- authority recovered by this tuple.
              simpa [hCurrent] using hCurrentAccess
            -- Processing the rest keeps already accessed addresses marked.
            exact process_authorizations_preserves_accessed_account
              rest step.1 step.2.1 step.2.2 chainId authority hAuthorityAccess

/-- Theorem 5: final refund balance equals the accumulated refund contribution. -/
theorem whole_list_refund_counter_property
  (auths : List AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256) :
  (process_authorizations auths sigma g A chainId).2.2.refundBalance =
    A.refundBalance +
      authorizationRefundContribution auths sigma g A chainId := by
  induction auths generalizing sigma g A with
  | nil =>
      simp [process_authorizations, authorizationRefundContribution]
      rw [UInt256_add_zero_literal]
  | cons tuple rest ih =>
      rw [head_tail_decomposition_for_authorization_lists]
      let step := processAuthorizationTuple tuple sigma g A chainId
      have hTail := ih step.1 step.2.1 step.2.2
      have hStep := processAuthorizationTuple_refundBalance tuple sigma g A chainId
      rw [hTail]
      rw [hStep]
      simp [authorizationRefundContribution, UInt256_add_assoc, step]

/-- Theorem 6: final authority nonce matches the valid occurrence increment. -/
theorem whole_list_authority_nonce_property
  (auths : List AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress) :
  ((process_authorizations auths sigma g A chainId).1.findD
      authority default).nonce =
    (sigma.findD authority default).nonce +
      authorizationNonceIncrement auths sigma g A chainId authority := by
  induction auths generalizing sigma g A with
  | nil =>
      simp [process_authorizations, authorizationNonceIncrement]
      rw [UInt256_add_zero_literal]
  | cons tuple rest ih =>
      rw [head_tail_decomposition_for_authorization_lists]
      let step := processAuthorizationTuple tuple sigma g A chainId
      have hTail := ih step.1 step.2.1 step.2.2
      have hStep := processAuthorizationTuple_nonce tuple sigma g A chainId authority
      rw [hTail]
      rw [hStep]
      simp [authorizationNonceIncrement, UInt256_add_assoc, step]

/-- Theorem 7: a failed tuple step is followed by processing the rest of the list. -/
theorem failed_tuple_continuation
  (tuple : AuthorizationTuple)
  (rest : List AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (result : AccountMap .EVM × UInt256 × Substate)
  (hFailure :
    AuthorizationFailureResult tuple sigma g A chainId result) :
  process_authorizations (tuple :: rest) sigma g A chainId =
    process_authorizations rest result.1 result.2.1 result.2.2 chainId := by
  have hStep :
      process_authorizations [tuple] sigma g A chainId = result :=
    invalid_tuple_skips_account_update_and_continues
      tuple sigma g A chainId result hFailure
  have hStep' :
      processAuthorizationTuple tuple sigma g A chainId =
        result := by
    rw [← process_authorizations_singleton_eq_step]
    exact hStep
  rw [head_tail_decomposition_for_authorization_lists]
  rw [hStep']

/-- Theorem 8: final authority code matches the last valid occurrence. -/
theorem last_valid_occurrence_determines_final_code
  (auths : List AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (authority : AccountAddress)
  (code : ByteArray)
  (hLast :
    authorizationLastValidCode auths sigma g A chainId authority = some code) :
  ∃ acc,
    (process_authorizations auths sigma g A chainId).1.find? authority =
        some acc ∧
      acc.code = code := by
  induction auths generalizing sigma g A code with
  | nil =>
      -- Case 1: the list is empty, so there is no last valid occurrence.
      simp [authorizationLastValidCode] at hLast
  | cons tuple rest ih =>
      rw [head_tail_decomposition_for_authorization_lists]
      let step := processAuthorizationTuple tuple sigma g A chainId
      cases hTail :
          authorizationLastValidCode rest step.1 step.2.1 step.2.2
            chainId authority with
      | some laterCode =>
          -- Case 4.2: the rest contains a later valid occurrence for this
          -- authority, so that later code is the one that determines the final
          -- account code.
          have hCodeEq : laterCode = code := by
            simpa [authorizationLastValidCode, step, hTail] using hLast
          rcases ih step.1 step.2.1 step.2.2 laterCode hTail with
            ⟨acc, hFind, hCode⟩
          refine ⟨acc, hFind, ?_⟩
          exact hCode.trans hCodeEq
      | none =>
          -- No later valid occurrence exists in the rest of the list.  The
          -- current tuple must therefore explain the selected code.
          have hCurrent :
              (match authorizationStepValidEffect tuple sigma chainId with
              | some effect =>
                if effect.authority == authority then some effect.nextCode else none
              | none =>
                none) = some code := by
            simpa [authorizationLastValidCode, step, hTail] using hLast
          cases hEffect : authorizationStepValidEffect tuple sigma chainId with
          | none =>
              -- Case 2: the current tuple has no valid code-writing effect.
              -- This contradicts hCurrent when the rest has no later code.
              simp [hEffect] at hCurrent
          | some effect =>
              by_cases hSame : (effect.authority == authority) = true
              · -- Case 4.1: the current tuple is a valid occurrence for the
                -- chosen authority, and no later valid occurrence exists.
                have hAuthorityEq : effect.authority = authority := by
                  exact (beq_iff_eq).1 hSame
                have hNextCode : effect.nextCode = code := by
                  simpa [hEffect, hSame] using hCurrent
                rcases
                  processAuthorizationTuple_records_valid_effect_code
                    tuple sigma g A chainId effect hEffect
                  with ⟨acc, hFind, hCode⟩
                have hFindAuthority :
                    step.1.find? authority = some acc := by
                  simpa [step, hAuthorityEq] using hFind
                have hTailPreserve :=
                  no_last_valid_code_preserves_find
                    rest step.1 step.2.1 step.2.2 chainId authority hTail
                refine ⟨acc, ?_, ?_⟩
                · rw [hTailPreserve]
                  exact hFindAuthority
                · exact hCode.trans hNextCode
              · -- Case 3: the current tuple has a valid effect, but for a
                -- different authority.  With no later code, this contradicts
                -- hCurrent.
                simp [hEffect, hSame] at hCurrent

end EVM
end EvmYul
