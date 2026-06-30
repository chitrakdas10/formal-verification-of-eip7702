import EvmYul.EVM.Semantics
import EvmYul.EVM.Gas

/-!
# Correctness Property 3: delegation indicator execution behavior

This file formalizes the EIP-7702 delegation-indicator behavior that is
represented by the current EvmYul model.

The proof targets are selected from the EIP-7702 rules saying that delegated
execution follows the address pointer in `0xef0100 || address`, precompile
delegation selects empty code, delegation chains stop after one lookup,
delegated-code resolution has warm/cold account-access effects, delegated
targets are added to `accessedAccounts`, and valid delegation indicators are
accepted by the modified sender-code exception.

The file is intentionally tied to the executable definitions:

* `effectiveToExecute` is the actual delegated-code resolver;
* `step` routes `CALL`, `CALLCODE`, `DELEGATECALL`, and `STATICCALL` through
  the shared `call` helper;
* `CdelegationResolution` is the delegated-target gas component;
* `delegationTargets` is the account-target extraction used by access updates;
* the sender-code exception is the same boolean condition used by
  `Conform.TestRunner`.
-/

namespace EvmYul
namespace EVM
namespace CorrectnessProperty3

-- The opcode-bridge theorems use `do` notation over `Except`.
-- A failed stack pop is represented as the same execution exception used by
-- the executable semantics.
local instance : MonadLift Option (Except EVM.ExecutionException) :=
  ⟨Option.option (.error .StackUnderflow) .ok⟩

/--
The call-entry access update used in `Semantics.call`: first record the
immediate call target, then record the delegated target if the target contains a
delegation indicator.
-/
def delegatedCallAccess
  (sigma : AccountMap .EVM)
  (target : AccountAddress)
  (A : Substate) :
  Substate :=
  let accessedAccounts :=
    (delegationTargets sigma target).foldl
      (init := A.accessedAccounts.insert target)
      (fun acc delegated => acc.insert delegated)
  { A with accessedAccounts := accessedAccounts }

/--
The transaction-destination access update used after authorization processing
in the `some t` transaction-recipient branch.
-/
def transactionDestinationDelegationAccess
  (sigma : AccountMap .EVM)
  (target : AccountAddress)
  (A : Substate) :
  Substate :=
  let accessedAccounts :=
    (delegationTargets sigma target).foldl
      (init := A.accessedAccounts)
      (fun acc delegated => acc.insert delegated)
  { A with accessedAccounts := accessedAccounts }

/--
The EIP-7702 sender-code exception condition mirrored from
`Conform.TestRunner`: reject nonempty sender code unless it is a valid
delegation indicator.
-/
def senderCodeRejectedByEip7702OriginationCheck (code : ByteArray) : Bool :=
  (code != ByteArray.empty) && !isDelegationDesignationCode code

/-! ## Bridges from affected opcodes to the shared call helper -/

/-!
The EIP names `CALL`, `CALLCODE`, `DELEGATECALL`, and `STATICCALL` separately.
In this codebase their `step` branches all route through the shared `call`
helper.  The four bridge theorems below are the traceability layer: they do not
re-prove the internals of `call`; they prove that each affected opcode reaches
the common function where delegation resolution is applied.
-/

/--
`CALL` is one of the EIP-7702 affected execution entry points.  This bridge
unfolds the executable `step` branch enough to show that, after a successful
stack pop, the branch invokes the shared `call` helper with the stack target as
the delegation-resolution target.
-/
theorem call_opcode_branch_invokes_shared_call_helper
  (f gasCost : Nat)
  (evmState : State)
  (stack : Stack UInt256)
  (gas targetWord value inOffset inSize outOffset outSize : UInt256)
  (hPop :
    evmState.stack.pop7 =
      some (stack, gas, targetWord, value, inOffset, inSize, outOffset, outSize)) :
  step (Nat.succ f) gasCost (some (.CALL, none)) evmState =
    (do
      let args ← liftM (some (stack, gas, targetWord, value, inOffset, inSize,
        outOffset, outSize))
      -- `pop7` returns a nested tuple.  Here:
      -- `args.1` is the remaining stack,
      -- `args.2.1` is gas,
      -- `args.2.2.1` is the target address word,
      -- `args.2.2.2.1` is the transferred value,
      -- `args.2.2.2.2.1` is input offset,
      -- `args.2.2.2.2.2.1` is input size,
      -- `args.2.2.2.2.2.2.1` is output offset,
      -- `args.2.2.2.2.2.2.2` is output size.
      let result ←
        call f gasCost evmState.executionEnv.blobVersionedHashes
          args.2.1
          (.ofNat evmState.executionEnv.codeOwner)
          args.2.2.1
          args.2.2.1
          args.2.2.2.1
          args.2.2.2.1
          args.2.2.2.2.1
          args.2.2.2.2.2.1
          args.2.2.2.2.2.2.1
          args.2.2.2.2.2.2.2
          evmState.executionEnv.perm
          { evmState with execLength := evmState.execLength + 1 }
      .ok (result.2.replaceStackAndIncrPC (args.1.push result.1))) := by
  -- Once the seven stack arguments are available, the `CALL` branch is exactly
  -- the displayed call to the shared helper.
  simp [step, hPop]

/--
`CALLCODE` also enters the shared `call` helper.  The theorem records the exact
argument routing used by the executable branch.
-/
theorem callcode_opcode_branch_invokes_shared_call_helper
  (f gasCost : Nat)
  (evmState : State)
  (stack : Stack UInt256)
  (gas targetWord value inOffset inSize outOffset outSize : UInt256)
  (hPop :
    evmState.stack.pop7 =
      some (stack, gas, targetWord, value, inOffset, inSize, outOffset, outSize)) :
  step (Nat.succ f) gasCost (some (.CALLCODE, none)) evmState =
    (do
      let args ← liftM (some (stack, gas, targetWord, value, inOffset, inSize,
        outOffset, outSize))
      -- Same `pop7` layout as `CALL`: stack, gas, target, value, input range,
      -- and output range.  The repeated `.2` projections just walk through
      -- Lean's nested-pair encoding of that tuple.
      let result ←
        call f gasCost evmState.executionEnv.blobVersionedHashes
          args.2.1
          (.ofNat evmState.executionEnv.codeOwner)
          (.ofNat evmState.executionEnv.codeOwner)
          args.2.2.1
          args.2.2.2.1
          args.2.2.2.1
          args.2.2.2.2.1
          args.2.2.2.2.2.1
          args.2.2.2.2.2.2.1
          args.2.2.2.2.2.2.2
          evmState.executionEnv.perm
          { evmState with execLength := evmState.execLength + 1 }
      .ok (result.2.replaceStackAndIncrPC (args.1.push result.1))) := by
  -- The proof unfolds only the executable `CALLCODE` branch and the successful
  -- stack-pop assumption.
  simp [step, hPop]

/--
`DELEGATECALL` enters the same shared `call` helper with its stack target as
the delegation-resolution target.
-/
theorem delegatecall_opcode_branch_invokes_shared_call_helper
  (f gasCost : Nat)
  (evmState : State)
  (stack : Stack UInt256)
  (gas targetWord inOffset inSize outOffset outSize : UInt256)
  (hPop :
    evmState.stack.pop6 =
      some (stack, gas, targetWord, inOffset, inSize, outOffset, outSize)) :
  step (Nat.succ f) gasCost (some (.DELEGATECALL, none)) evmState =
    (do
      let args ← liftM (some (stack, gas, targetWord, inOffset, inSize, outOffset,
        outSize))
      -- `pop6` returns stack, gas, target, input offset, input size, output
      -- offset, and output size.  Therefore:
      -- `args.2.1` is gas,
      -- `args.2.2.1` is the target address word,
      -- `args.2.2.2.1` is input offset,
      -- `args.2.2.2.2.1` is input size,
      -- `args.2.2.2.2.2.1` is output offset,
      -- `args.2.2.2.2.2.2` is output size.
      let result ←
        call f gasCost evmState.executionEnv.blobVersionedHashes
          args.2.1
          (.ofNat evmState.executionEnv.source)
          (.ofNat evmState.executionEnv.codeOwner)
          args.2.2.1
          { val := 0 }
          evmState.executionEnv.weiValue
          args.2.2.2.1
          args.2.2.2.2.1
          args.2.2.2.2.2.1
          args.2.2.2.2.2.2
          evmState.executionEnv.perm
          { evmState with execLength := evmState.execLength + 1 }
      .ok (result.2.replaceStackAndIncrPC (args.1.push result.1))) := by
  -- `DELEGATECALL` has six stack arguments, but still reaches the same `call`
  -- helper used by the other affected call opcodes.
  simp [step, hPop]

/--
`STATICCALL` enters the same shared `call` helper with its stack target as the
delegation-resolution target.
-/
theorem staticcall_opcode_branch_invokes_shared_call_helper
  (f gasCost : Nat)
  (evmState : State)
  (stack : Stack UInt256)
  (gas targetWord inOffset inSize outOffset outSize : UInt256)
  (hPop :
    evmState.stack.pop6 =
      some (stack, gas, targetWord, inOffset, inSize, outOffset, outSize)) :
  step (Nat.succ f) gasCost (some (.STATICCALL, none)) evmState =
    (do
      let args ← liftM (some (stack, gas, targetWord, inOffset, inSize, outOffset,
        outSize))
      -- Same `pop6` layout as `DELEGATECALL`: gas, target, input range, and
      -- output range are obtained by walking through the nested tuple.
      let result ←
        call f gasCost evmState.executionEnv.blobVersionedHashes
          args.2.1
          (.ofNat evmState.executionEnv.codeOwner)
          args.2.2.1
          args.2.2.1
          { val := 0 }
          { val := 0 }
          args.2.2.2.1
          args.2.2.2.2.1
          args.2.2.2.2.2.1
          args.2.2.2.2.2.2
          false
          { evmState with execLength := evmState.execLength + 1 }
      .ok (result.2.replaceStackAndIncrPC (args.1.push result.1))) := by
  -- `STATICCALL` also reaches `call`; its branch fixes the value fields to zero
  -- and disables state modification.
  simp [step, hPop]

/-! ## Main CP3 properties -/

/-!
The remaining eight properties state the selected EIP-7702 delegation behavior
at the helper level used by the executable semantics: effective code selection,
precompile delegation, one-step lookup, access/gas effects, destination access,
and the modified sender-code exception.
-/

/--
Property 3.1: non-precompile delegated-code lookup follows the pointer stored
in the delegation indicator and returns the target account's code.
-/
theorem affected_entry_points_follow_delegation_pointer
  (sigma : AccountMap .EVM)
  (authority target : AccountAddress)
  (targetAcc : Account .EVM)
  (hDelegates :
    delegationTargetOfCode? (sigma.findD authority default).code =
      some target)
  (hNotPrecompile : isDelegationPrecompileTarget target = false)
  (hTargetAccount : sigma.find? target = some targetAcc) :
  effectiveToExecute sigma authority = ToExecute.Code targetAcc.code := by
  -- `effectiveToExecute` first extracts the delegated target from `authority`;
  -- because the target is not a precompile and exists in `sigma`, its code is
  -- selected for execution.
  simp
    [ effectiveToExecute
    , delegatedTarget?
    , hDelegates
    , hNotPrecompile
    , hTargetAccount
    ]

/--
Property 3.2: delegation to a precompile selects empty code.  The EIP's
separate success-with-enough-gas statement is outside this helper-level code
selection theorem.
-/
theorem precompile_delegation_selects_empty_code
  (sigma : AccountMap .EVM)
  (authority target : AccountAddress)
  (hDelegates :
    delegationTargetOfCode? (sigma.findD authority default).code =
      some target)
  (hPrecompile : isDelegationPrecompileTarget target = true) :
  effectiveToExecute sigma authority = ToExecute.Code default := by
  -- The precompile branch is handled before reading account code from the
  -- delegated target, so the selected code is empty.
  simp
    [ effectiveToExecute
    , delegatedTarget?
    , hDelegates
    , hPrecompile
    ]

/--
Property 3.3: delegation resolution stops after the first target.  Even if the
first target's code is itself a delegation indicator, `effectiveToExecute`
returns the first target's code and does not recursively follow the chain.
-/
theorem delegation_resolution_stops_after_first_target
  (sigma : AccountMap .EVM)
  (authority firstTarget secondTarget : AccountAddress)
  (firstTargetAcc : Account .EVM)
  (hDelegates :
    delegationTargetOfCode? (sigma.findD authority default).code =
      some firstTarget)
  (hFirstNotPrecompile : isDelegationPrecompileTarget firstTarget = false)
  (hFirstAccount : sigma.find? firstTarget = some firstTargetAcc)
  (_hFirstTargetDelegates :
    delegationTargetOfCode? firstTargetAcc.code = some secondTarget) :
  effectiveToExecute sigma authority = ToExecute.Code firstTargetAcc.code := by
  -- The hypothesis about `secondTarget` is intentionally unused: the executable
  -- resolver returns the first target's code and does not follow another link.
  simp
    [ effectiveToExecute
    , delegatedTarget?
    , hDelegates
    , hFirstNotPrecompile
    , hFirstAccount
    ]

/--
Property 3.4: the delegated-target gas component is exactly the warm/cold
account-access cost for the delegated target after the immediate target has
been marked as accessed.
-/
theorem delegated_resolution_warm_or_cold_target_cost
  (sigma : AccountMap .EVM)
  (A : Substate)
  (target delegated : AccountAddress)
  (hTargets : delegationTargets sigma target = [delegated]) :
  CdelegationResolution target sigma A =
    if (A.accessedAccounts.insert target).contains delegated then
      GasConstants.Gwarmaccess
    else
      GasConstants.Gcoldaccountaccess := by
  -- `CdelegationResolution` delegates the cost decision to `Caccess` after the
  -- immediate target has been marked as accessed.
  simp [CdelegationResolution, Caccess, hTargets]

/--
Property 3.5: when the shared call-entry update sees a delegated target, that
target is inserted into `accessedAccounts`.
-/
theorem delegated_call_target_is_accessed
  (sigma : AccountMap .EVM)
  (A : Substate)
  (target delegated : AccountAddress)
  (hTargets : delegationTargets sigma target = [delegated]) :
  (delegatedCallAccess sigma target A).accessedAccounts.contains delegated =
    true := by
  -- The fold inserts the single delegated target into the accessed-account set.
  simp
    [ delegatedCallAccess
    , hTargets
    , Batteries.RBSet.mem_insert_self
    ]

/--
Property 3.6: if a transaction destination has a delegation target, the
post-authorization destination-access update inserts that delegated target into
`accessedAccounts`.
-/
theorem transaction_destination_delegation_target_is_accessed
  (sigma : AccountMap .EVM)
  (A : Substate)
  (target delegated : AccountAddress)
  (hTargets : delegationTargets sigma target = [delegated]) :
  (transactionDestinationDelegationAccess sigma target A).accessedAccounts.contains
      delegated = true := by
  -- The transaction-destination update uses the same delegated-target list and
  -- records the delegated target in `accessedAccounts`.
  simp
    [ transactionDestinationDelegationAccess
    , hTargets
    , Batteries.RBSet.mem_insert_self
    ]

/--
Property 3.7: valid delegation-indicator sender code is not rejected by the
modified EIP-3607 sender-code exception.
-/
theorem delegation_indicator_sender_code_not_rejected
  (code : ByteArray)
  (hDelegation : isDelegationDesignationCode code = true) :
  senderCodeRejectedByEip7702OriginationCheck code = false := by
  -- The modified sender-code check accepts valid delegation indicators.
  simp [senderCodeRejectedByEip7702OriginationCheck, hDelegation]

/--
Property 3.8: nonempty code that is not a valid delegation indicator is
rejected by the EIP-7702 sender-code exception.
-/
theorem non_delegation_code_rejected_by_origination_exception
  (code : ByteArray)
  (hNonempty : (code != ByteArray.empty) = true)
  (hNotDelegation : isDelegationDesignationCode code = false) :
  senderCodeRejectedByEip7702OriginationCheck code = true := by
  -- Nonempty code without the delegation-indicator shape is still rejected.
  simp [senderCodeRejectedByEip7702OriginationCheck, hNonempty, hNotDelegation]

end CorrectnessProperty3
end EVM
end EvmYul
