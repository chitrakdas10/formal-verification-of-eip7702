import EvmYul.EVM.Semantics

/-!
# Correctness Property 2: Delegation persistence

This file formalizes the EIP-7702 persistence rule:

If transaction execution fails, the processed delegation indicators are not
rolled back.

The proof is deliberately scoped to the execution boundary after
authorization-list processing. Correctness Property 1 proves which code updates
exist in the post-authorization state. This file assumes such a code update is
already present there, then proves it is still present when execution returns an
error or a revert-shaped unsuccessful result.

The file does not prove the internals of code execution. Instead, it ties the
property to the actual `Lambda` and `Theta` call shapes used by `Υ`, where
`sigmaAuth` is passed both as the execution input state and as the state used
after failed or reverted execution. Preservation through later transaction
cleanup is a separate target.
-/

namespace EvmYul
namespace EVM
namespace CorrectnessProperty2

/--
The result type returned by the contract-creation execution function `Lambda`.
-/
abbrev CreationExecutionResult :=
  Except EVM.ExecutionException
    ( AccountAddress
    × Batteries.RBSet AccountAddress compare
    × AccountMap .EVM
    × UInt256
    × Substate
    × Bool
    × ByteArray
    )

/--
The result type returned by the message-call execution function `Theta`.
-/
abbrev CallExecutionResult :=
  Except EVM.ExecutionException
    ( Batteries.RBSet AccountAddress compare
    × AccountMap .EVM
    × UInt256
    × Substate
    × Bool
    × ByteArray
    )

/--
The state selected by the transaction boundary after a `Lambda` result.

For `.error`, the transaction boundary selects `sigmaAuth`. For `.ok`, it uses
the state returned by `Lambda`. Revert-shaped `.ok` results are handled below by
specializing this boundary to the result shape used by `Lambda` for revert.
-/
def creationExecutionBoundary
  (sigmaAuth : AccountMap .EVM)
  (AAuth : Substate)
  (result : CreationExecutionResult) :
  AccountMap .EVM × UInt256 × Substate × Bool :=
  match result with
  | .ok (_, _, sigmaP, g', A, z, _) => (sigmaP, g', A, z)
  | .error _ => (sigmaAuth, ⟨0⟩, AAuth, false)

/--
The state selected by the transaction boundary after a `Theta` result.

For `.error`, the transaction boundary selects `sigmaAuth`. For `.ok`, it uses
the state returned by `Theta`.
-/
def callExecutionBoundary
  (sigmaAuth : AccountMap .EVM)
  (AAuth : Substate)
  (result : CallExecutionResult) :
  AccountMap .EVM × UInt256 × Substate × Bool :=
  match result with
  | .ok (_, sigmaP, g', A, z, _) => (sigmaP, g', A, z)
  | .error _ => (sigmaAuth, ⟨0⟩, AAuth, false)

/--
An authorization-produced code effect is present for `authority` in `sigma`
when the authority account exists in `sigma` and its code field is exactly
`code`.

Property 1 proves when this predicate is established. Property 2 proves that the
execution boundary preserves it once it is present in `sigmaAuth`.
-/
def authorizationCodeEffectPresent
  (sigma : AccountMap .EVM)
  (authority : AccountAddress)
  (code : ByteArray) :
  Prop :=
  exists acc, sigma.find? authority = some acc ∧ acc.code = code

/--
If `Lambda` returns `.error`, the transaction boundary selects `sigmaAuth`.
-/
theorem failed_creation_execution_branch_selects_post_authorization_state
  (sigmaAuth : AccountMap .EVM)
  (AAuth : Substate)
  (result : CreationExecutionResult)
  (e : EVM.ExecutionException)
  (hFailure : result = .error e) :
  (creationExecutionBoundary sigmaAuth AAuth result).1 = sigmaAuth := by
  simp [creationExecutionBoundary, hFailure]

/--
If `Theta` returns `.error`, the transaction boundary selects `sigmaAuth`.
-/
theorem failed_call_execution_branch_selects_post_authorization_state
  (sigmaAuth : AccountMap .EVM)
  (AAuth : Substate)
  (result : CallExecutionResult)
  (e : EVM.ExecutionException)
  (hFailure : result = .error e) :
  (callExecutionBoundary sigmaAuth AAuth result).1 = sigmaAuth := by
  simp [callExecutionBoundary, hFailure]

/--
If the `Lambda` result is revert-shaped with state component `sigmaAuth`, the
transaction boundary selects `sigmaAuth`.
-/
theorem reverted_creation_execution_branch_selects_post_authorization_state
  (sigmaAuth : AccountMap .EVM)
  (AAuth : Substate)
  (createdAddress : AccountAddress)
  (createdAccounts : Batteries.RBSet AccountAddress compare)
  (gRemaining : UInt256)
  (AAfter : Substate)
  (output : ByteArray) :
  (creationExecutionBoundary sigmaAuth AAuth
    (.ok (createdAddress, createdAccounts, sigmaAuth, gRemaining, AAfter,
      false, output))).1 = sigmaAuth := by
  simp [creationExecutionBoundary]

/--
If the `Theta` result is revert-shaped with state component `sigmaAuth`, the
transaction boundary selects `sigmaAuth`.
-/
theorem reverted_call_execution_branch_selects_post_authorization_state
  (sigmaAuth : AccountMap .EVM)
  (AAuth : Substate)
  (createdAccounts : Batteries.RBSet AccountAddress compare)
  (gRemaining : UInt256)
  (AAfter : Substate)
  (output : ByteArray) :
  (callExecutionBoundary sigmaAuth AAuth
    (.ok (createdAccounts, sigmaAuth, gRemaining, AAfter, false, output))).1 =
      sigmaAuth := by
  simp [callExecutionBoundary]

/--
The `.error` case for the actual `Lambda` call shape used by `Υ`.

The two `sigmaAuth` arguments are the execution input state and the revert
target passed to `Lambda`.
-/
theorem failed_lambda_call_selects_post_authorization_state
  (fuel : ℕ)
  (blobVersionedHashes : List ByteArray)
  (createdAccounts : Batteries.RBSet AccountAddress compare)
  (genesisBlockHeader : BlockHeader)
  (blocks : ProcessedBlocks)
  (sigmaAuth : AccountMap .EVM)
  (AAuth : Substate)
  (sender origin : AccountAddress)
  (gAuth gasPrice value : UInt256)
  (initCode : ByteArray)
  (depth : UInt256)
  (salt : Option ByteArray)
  (header : BlockHeader)
  (canModify : Bool)
  (e : EVM.ExecutionException)
  (hFailure :
    Lambda fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin gAuth gasPrice value initCode
      depth salt header canModify = .error e) :
  (creationExecutionBoundary sigmaAuth AAuth
    (Lambda fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin gAuth gasPrice value initCode
      depth salt header canModify)).1 = sigmaAuth := by
  exact failed_creation_execution_branch_selects_post_authorization_state
    sigmaAuth AAuth
    (Lambda fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin gAuth gasPrice value initCode
      depth salt header canModify)
    e hFailure

/--
The `.error` case for the actual `Theta` call shape used by `Υ`.
-/
theorem failed_theta_call_selects_post_authorization_state
  (fuel : Nat)
  (blobVersionedHashes : List ByteArray)
  (createdAccounts : Batteries.RBSet AccountAddress compare)
  (genesisBlockHeader : BlockHeader)
  (blocks : ProcessedBlocks)
  (sigmaAuth : AccountMap .EVM)
  (AAuth : Substate)
  (sender origin recipient : AccountAddress)
  (codeToExecute : ToExecute .EVM)
  (gAuth gasPrice value callValue : UInt256)
  (calldata : ByteArray)
  (depth : Nat)
  (header : BlockHeader)
  (canModify : Bool)
  (e : EVM.ExecutionException)
  (hFailure :
    Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin recipient codeToExecute gAuth
      gasPrice value callValue calldata depth header canModify = .error e) :
  (callExecutionBoundary sigmaAuth AAuth
    (Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin recipient codeToExecute gAuth
      gasPrice value callValue calldata depth header canModify)).1 =
      sigmaAuth := by
  exact failed_call_execution_branch_selects_post_authorization_state
    sigmaAuth AAuth
    (Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin recipient codeToExecute gAuth
      gasPrice value callValue calldata depth header canModify)
    e hFailure

/--
The exact transaction-call variant of the failed `Theta` case, including
`get_effective_toExecute sigmaAuth recipient`.
-/
theorem failed_theta_transaction_call_selects_post_authorization_state
  (fuel : Nat)
  (blobVersionedHashes : List ByteArray)
  (createdAccounts : Batteries.RBSet AccountAddress compare)
  (genesisBlockHeader : BlockHeader)
  (blocks : ProcessedBlocks)
  (sigmaAuth : AccountMap .EVM)
  (AAuth : Substate)
  (sender origin recipient : AccountAddress)
  (gAuth gasPrice value callValue : UInt256)
  (calldata : ByteArray)
  (depth : Nat)
  (header : BlockHeader)
  (canModify : Bool)
  (e : EVM.ExecutionException)
  (hFailure :
    Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin recipient
      (get_effective_toExecute sigmaAuth recipient) gAuth gasPrice value
      callValue calldata depth header canModify = .error e) :
  (callExecutionBoundary sigmaAuth AAuth
    (Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin recipient
      (get_effective_toExecute sigmaAuth recipient) gAuth gasPrice value
      callValue calldata depth header canModify)).1 = sigmaAuth := by
  exact failed_theta_call_selects_post_authorization_state
    fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks sigmaAuth
    AAuth sender origin recipient (get_effective_toExecute sigmaAuth recipient)
    gAuth gasPrice value callValue calldata depth header canModify e hFailure

/--
The revert-shaped `.ok` case for the actual `Lambda` call shape used by `Υ`.
-/
theorem reverted_lambda_call_selects_post_authorization_state
  (fuel : ℕ)
  (blobVersionedHashes : List ByteArray)
  (createdAccounts : Batteries.RBSet AccountAddress compare)
  (genesisBlockHeader : BlockHeader)
  (blocks : ProcessedBlocks)
  (sigmaAuth : AccountMap .EVM)
  (AAuth : Substate)
  (sender origin : AccountAddress)
  (gAuth gasPrice value : UInt256)
  (initCode : ByteArray)
  (depth : UInt256)
  (salt : Option ByteArray)
  (header : BlockHeader)
  (canModify : Bool)
  (createdAddress : AccountAddress)
  (createdAccountsAfter : Batteries.RBSet AccountAddress compare)
  (gRemaining : UInt256)
  (AAfter : Substate)
  (output : ByteArray)
  (hRevert :
    Lambda fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin gAuth gasPrice value initCode
      depth salt header canModify =
        .ok (createdAddress, createdAccountsAfter, sigmaAuth, gRemaining,
          AAfter, false, output)) :
  (creationExecutionBoundary sigmaAuth AAuth
    (Lambda fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin gAuth gasPrice value initCode
      depth salt header canModify)).1 = sigmaAuth := by
  rw [hRevert]
  exact reverted_creation_execution_branch_selects_post_authorization_state
    sigmaAuth AAuth createdAddress createdAccountsAfter gRemaining AAfter output

/--
The revert-shaped `.ok` case for the actual `Theta` call shape used by `Υ`.
-/
theorem reverted_theta_call_selects_post_authorization_state
  (fuel : Nat)
  (blobVersionedHashes : List ByteArray)
  (createdAccounts : Batteries.RBSet AccountAddress compare)
  (genesisBlockHeader : BlockHeader)
  (blocks : ProcessedBlocks)
  (sigmaAuth : AccountMap .EVM)
  (AAuth : Substate)
  (sender origin recipient : AccountAddress)
  (codeToExecute : ToExecute .EVM)
  (gAuth gasPrice value callValue : UInt256)
  (calldata : ByteArray)
  (depth : Nat)
  (header : BlockHeader)
  (canModify : Bool)
  (createdAccountsAfter : Batteries.RBSet AccountAddress compare)
  (gRemaining : UInt256)
  (AAfter : Substate)
  (output : ByteArray)
  (hRevert :
    Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin recipient codeToExecute gAuth
      gasPrice value callValue calldata depth header canModify =
        .ok (createdAccountsAfter, sigmaAuth, gRemaining, AAfter, false,
          output)) :
  (callExecutionBoundary sigmaAuth AAuth
    (Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin recipient codeToExecute gAuth
      gasPrice value callValue calldata depth header canModify)).1 =
      sigmaAuth := by
  rw [hRevert]
  exact reverted_call_execution_branch_selects_post_authorization_state
    sigmaAuth AAuth createdAccountsAfter gRemaining AAfter output

/--
The exact transaction-call variant of the reverted `Theta` case, including
`get_effective_toExecute sigmaAuth recipient`.
-/
theorem reverted_theta_transaction_call_selects_post_authorization_state
  (fuel : Nat)
  (blobVersionedHashes : List ByteArray)
  (createdAccounts : Batteries.RBSet AccountAddress compare)
  (genesisBlockHeader : BlockHeader)
  (blocks : ProcessedBlocks)
  (sigmaAuth : AccountMap .EVM)
  (AAuth : Substate)
  (sender origin recipient : AccountAddress)
  (gAuth gasPrice value callValue : UInt256)
  (calldata : ByteArray)
  (depth : Nat)
  (header : BlockHeader)
  (canModify : Bool)
  (createdAccountsAfter : Batteries.RBSet AccountAddress compare)
  (gRemaining : UInt256)
  (AAfter : Substate)
  (output : ByteArray)
  (hRevert :
    Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin recipient
      (get_effective_toExecute sigmaAuth recipient) gAuth gasPrice value
      callValue calldata depth header canModify =
        .ok (createdAccountsAfter, sigmaAuth, gRemaining, AAfter, false,
          output)) :
  (callExecutionBoundary sigmaAuth AAuth
    (Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin recipient
      (get_effective_toExecute sigmaAuth recipient) gAuth gasPrice value
      callValue calldata depth header canModify)).1 = sigmaAuth := by
  exact reverted_theta_call_selects_post_authorization_state
    fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks sigmaAuth
    AAuth sender origin recipient (get_effective_toExecute sigmaAuth recipient)
    gAuth gasPrice value callValue calldata depth header canModify
    createdAccountsAfter gRemaining AAfter output hRevert

/--
The execution-boundary cases used by Correctness Property 2.

The predicate covers the actual post-authorization `Lambda` and transaction
`Theta` call shapes used by the transaction semantics. It records execution
errors and revert-shaped unsuccessful returns; it does not claim to verify the
internal execution relation itself.

There are exactly four cases here:
1. contract creation (`Lambda`) returns `.error`;
2. transaction call (`Theta`) returns `.error`;
3. contract creation returns a revert-shaped `.ok` with `success = false`;
4. transaction call returns a revert-shaped `.ok` with `success = false`.

In every case, `sigmaAuth` is the state selected at the execution boundary.
-/
def failedExecutionBoundary
  (sigmaAuth : AccountMap .EVM)
  (AAuth : Substate)
  (sigmaSelected : AccountMap .EVM) :
  Prop :=
  (∃ (fuel : Nat)
      (blobVersionedHashes : List ByteArray)
      (createdAccounts : Batteries.RBSet AccountAddress compare)
      (genesisBlockHeader : BlockHeader)
      (blocks : ProcessedBlocks)
      (sender origin : AccountAddress)
      (gAuth gasPrice value : UInt256)
      (initCode : ByteArray)
      (depth : UInt256)
      (salt : Option ByteArray)
      (header : BlockHeader)
      (canModify : Bool)
      (e : EVM.ExecutionException),
    Lambda fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin gAuth gasPrice value initCode
      depth salt header canModify = .error e ∧
    sigmaSelected =
      (creationExecutionBoundary sigmaAuth AAuth
        (Lambda fuel blobVersionedHashes createdAccounts genesisBlockHeader
          blocks sigmaAuth sigmaAuth AAuth sender origin gAuth gasPrice value
          initCode depth salt header canModify)).1)
  ∨
  (∃ (fuel : Nat)
      (blobVersionedHashes : List ByteArray)
      (createdAccounts : Batteries.RBSet AccountAddress compare)
      (genesisBlockHeader : BlockHeader)
      (blocks : ProcessedBlocks)
      (sender origin recipient : AccountAddress)
      (gAuth gasPrice value callValue : UInt256)
      (calldata : ByteArray)
      (depth : Nat)
      (header : BlockHeader)
      (canModify : Bool)
      (e : EVM.ExecutionException),
    Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin recipient
      (get_effective_toExecute sigmaAuth recipient) gAuth gasPrice value
      callValue calldata depth header canModify = .error e ∧
    sigmaSelected =
      (callExecutionBoundary sigmaAuth AAuth
        (Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
          sigmaAuth sigmaAuth AAuth sender origin recipient
          (get_effective_toExecute sigmaAuth recipient) gAuth gasPrice value
          callValue calldata depth header canModify)).1)
  ∨
  (∃ (fuel : Nat)
      (blobVersionedHashes : List ByteArray)
      (createdAccounts : Batteries.RBSet AccountAddress compare)
      (genesisBlockHeader : BlockHeader)
      (blocks : ProcessedBlocks)
      (sender origin : AccountAddress)
      (gAuth gasPrice value : UInt256)
      (initCode : ByteArray)
      (depth : UInt256)
      (salt : Option ByteArray)
      (header : BlockHeader)
      (canModify : Bool)
      (createdAddress : AccountAddress)
      (createdAccountsAfter : Batteries.RBSet AccountAddress compare)
      (gRemaining : UInt256)
      (AAfter : Substate)
      (output : ByteArray),
    Lambda fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin gAuth gasPrice value initCode
      depth salt header canModify =
        .ok (createdAddress, createdAccountsAfter, sigmaAuth, gRemaining,
          AAfter, false, output) ∧
    sigmaSelected =
      (creationExecutionBoundary sigmaAuth AAuth
        (Lambda fuel blobVersionedHashes createdAccounts genesisBlockHeader
          blocks sigmaAuth sigmaAuth AAuth sender origin gAuth gasPrice value
          initCode depth salt header canModify)).1)
  ∨
  (∃ (fuel : Nat)
      (blobVersionedHashes : List ByteArray)
      (createdAccounts : Batteries.RBSet AccountAddress compare)
      (genesisBlockHeader : BlockHeader)
      (blocks : ProcessedBlocks)
      (sender origin recipient : AccountAddress)
      (gAuth gasPrice value callValue : UInt256)
      (calldata : ByteArray)
      (depth : Nat)
      (header : BlockHeader)
      (canModify : Bool)
      (createdAccountsAfter : Batteries.RBSet AccountAddress compare)
      (gRemaining : UInt256)
      (AAfter : Substate)
      (output : ByteArray),
    Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
      sigmaAuth sigmaAuth AAuth sender origin recipient
      (get_effective_toExecute sigmaAuth recipient) gAuth gasPrice value
      callValue calldata depth header canModify =
        .ok (createdAccountsAfter, sigmaAuth, gRemaining, AAfter, false,
          output) ∧
    sigmaSelected =
      (callExecutionBoundary sigmaAuth AAuth
        (Θ fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
          sigmaAuth sigmaAuth AAuth sender origin recipient
          (get_effective_toExecute sigmaAuth recipient) gAuth gasPrice value
          callValue calldata depth header canModify)).1)

/--
Every CP2 execution-boundary case selects `sigmaAuth`.

The proof follows the four alternatives in `failedExecutionBoundary`.  Each
alternative is reduced to the corresponding helper theorem above, which is tied
to the actual `Lambda` or transaction-level `Theta` call shape.
-/
theorem failedExecutionBoundary_selects_post_authorization_state
  (sigmaAuth : AccountMap .EVM)
  (AAuth : Substate)
  (sigmaSelected : AccountMap .EVM)
  (hFailure : failedExecutionBoundary sigmaAuth AAuth sigmaSelected) :
  sigmaSelected = sigmaAuth := by
  rcases hFailure with hCreationError | hRest
  · rcases hCreationError with
      ⟨fuel, blobVersionedHashes, createdAccounts, genesisBlockHeader, blocks,
       sender, origin, gAuth, gasPrice, value, initCode, depth, salt, header,
       canModify, e, hResult, hSelected⟩
    have hState :=
      failed_lambda_call_selects_post_authorization_state
        fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
        sigmaAuth AAuth sender origin gAuth gasPrice value initCode depth salt
        header canModify e hResult
    rw [hSelected, hState]
  rcases hRest with hCallError | hRest
  · rcases hCallError with
      ⟨fuel, blobVersionedHashes, createdAccounts, genesisBlockHeader, blocks,
       sender, origin, recipient, gAuth, gasPrice, value, callValue, calldata,
       depth, header, canModify, e, hResult, hSelected⟩
    have hState :=
      failed_theta_transaction_call_selects_post_authorization_state
        fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
        sigmaAuth AAuth sender origin recipient gAuth gasPrice value callValue
        calldata depth header canModify e hResult
    rw [hSelected, hState]
  rcases hRest with hCreationRevert | hCallRevert
  · rcases hCreationRevert with
      ⟨fuel, blobVersionedHashes, createdAccounts, genesisBlockHeader, blocks,
       sender, origin, gAuth, gasPrice, value, initCode, depth, salt, header,
       canModify, createdAddress, createdAccountsAfter, gRemaining, AAfter,
       output, hResult, hSelected⟩
    have hState :=
      reverted_lambda_call_selects_post_authorization_state
        fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
        sigmaAuth AAuth sender origin gAuth gasPrice value initCode depth salt
        header canModify createdAddress createdAccountsAfter gRemaining AAfter
        output hResult
    rw [hSelected, hState]
  · rcases hCallRevert with
      ⟨fuel, blobVersionedHashes, createdAccounts, genesisBlockHeader, blocks,
       sender, origin, recipient, gAuth, gasPrice, value, callValue, calldata,
       depth, header, canModify, createdAccountsAfter, gRemaining, AAfter,
       output, hResult, hSelected⟩
    have hState :=
      reverted_theta_transaction_call_selects_post_authorization_state
        fuel blobVersionedHashes createdAccounts genesisBlockHeader blocks
        sigmaAuth AAuth sender origin recipient gAuth gasPrice value callValue
        calldata depth header canModify createdAccountsAfter gRemaining AAfter
        output hResult
    rw [hSelected, hState]

/--
Theorem 1: a single authorization code effect survives failed or reverted
execution.

The hypothesis `hCodeEffect` is the bridge from Property 1: after processing
the singleton authorization list, the authorization-produced code update is
present in the actual post-authorization state. The execution-boundary
hypothesis says that execution ended in one of the CP2 failure or revert cases.
All such cases select that same post-authorization state, so the same code
update is present in the selected state.
-/
theorem single_authorization_code_effect_survives_failed_execution
  (tuple : AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (AExec : Substate)
  (sigmaSelected : AccountMap .EVM)
  (authority : AccountAddress)
  (code : ByteArray)
  (hCodeEffect :
    authorizationCodeEffectPresent
      (process_authorizations [tuple] sigma g A chainId).1 authority code)
  (hFailure :
    failedExecutionBoundary
      (process_authorizations [tuple] sigma g A chainId).1
      AExec
      sigmaSelected) :
  authorizationCodeEffectPresent sigmaSelected authority code := by
  have hState :=
    failedExecutionBoundary_selects_post_authorization_state
      (process_authorizations [tuple] sigma g A chainId).1
      AExec
      sigmaSelected hFailure
  rw [hState]
  exact hCodeEffect

/--
Theorem 2: every authorization-list code effect survives failed or reverted
execution.

The hypothesis `hCodeEffect` is the bridge from Property 1: after processing
the whole authorization list, `authority` has the code selected by the valid
authorization-list behavior in the actual post-authorization state. If the
following execution boundary is one of the CP2 failure or revert cases, the
selected state is that same post-authorization state, so the selected state has
the same code for that authority.
-/
theorem authorization_list_code_effects_survive_failed_execution
  (auths : List AuthorizationTuple)
  (sigma : AccountMap .EVM)
  (g : UInt256)
  (A : Substate)
  (chainId : UInt256)
  (AExec : Substate)
  (authority : AccountAddress)
  (code : ByteArray)
  (sigmaSelected : AccountMap .EVM)
  (hCodeEffect :
    authorizationCodeEffectPresent
      (process_authorizations auths sigma g A chainId).1 authority code)
  (hFailure :
    failedExecutionBoundary
      (process_authorizations auths sigma g A chainId).1
      AExec
      sigmaSelected) :
  authorizationCodeEffectPresent sigmaSelected authority code := by
  have hState :=
    failedExecutionBoundary_selects_post_authorization_state
      (process_authorizations auths sigma g A chainId).1
      AExec
      sigmaSelected hFailure
  rw [hState]
  exact hCodeEffect

end CorrectnessProperty2
end EVM
end EvmYul
