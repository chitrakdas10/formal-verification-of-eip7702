import EvmYul.EVM.State
import EvmYul.EVM.Semantics
import EvmYul.EVM.Gas
import EvmYul.Wheels

import EvmYul.State.TransactionOps
import EvmYul.State.Withdrawal

import EvmYul.Maps.AccountMap

import EvmYul.Pretty
import EvmYul.Wheels

import Conform.Exception
import Conform.Model
import Conform.TestParser

namespace EvmYul

namespace Conform

def VerySlowTests : Array String := #[]

def GlobalBlacklist : Array String := VerySlowTests

abbrev TestId : Type := System.FilePath × String

def PersistentAccountMap.toAccountMap (self : PersistentAccountMap .EVM) : AccountMap .EVM :=
  self.foldl addAccount default
  where addAccount s addr acc :=
    let account : Account .EVM :=
      {
        tstorage := ∅
        nonce    := acc.nonce
        balance  := acc.balance
        code     := acc.code
        storage  := acc.storage.toEvmYulStorage
      }
    s.insert addr account

def PersistentAccountMap.toEVMState (self : PersistentAccountMap .EVM) : EVM.State :=
  self.foldl addAccount default
  where addAccount s addr acc :=
    let account : Account .EVM :=
      {
        tstorage := ∅
        nonce    := acc.nonce
        balance  := acc.balance
        code     := acc.code
        storage  := acc.storage.toEvmYulStorage
      }
    { s with toState := s.setAccount addr account }

def Pre.toEVMState : Pre → EVM.State := PersistentAccountMap.toEVMState

def TestMap.toTests (self : TestMap) : List (String × TestEntry) := self.toList

def Post.toEVMState : Post → EVM.State := PersistentAccountMap.toEVMState

local instance : Inhabited EVM.Transformer where
  default := λ _ ↦ default

private def compareWithEVMdefaults (s₁ s₂ : EvmYul.Storage) : Bool :=
  withDefault s₁ == withDefault s₂
  where
    withDefault (s : EvmYul.Storage) : EvmYul.Storage := if s.contains ⟨0⟩ then s else s.insert ⟨0⟩ ⟨0⟩

def storageComplement (m₁ m₂ : PersistentAccountMap .EVM) : PersistentAccountMap .EVM := Id.run do
  let mut result : PersistentAccountMap .EVM := m₁
  for ⟨k₂, v₂⟩ in m₂.toList do
    match m₁.find? k₂ with
    | .none => continue
    | .some v₁ => if v₁ == v₂ then result := result.erase k₂ else continue
  return result

def storageΔ (m₁ m₂ : PersistentAccountMap .EVM) : PersistentAccountMap .EVM × PersistentAccountMap .EVM :=
  (storageComplement m₁ m₂, storageComplement m₂ m₁)

section

private def almostBEqButNotQuiteEvmYulState (s₁ s₂ : PersistentAccountMap .EVM) : Except String Bool := do
  if s₁ == s₂ then .ok true else throw "state mismatch"

private def almostBEqButNotQuite (s₁ s₂ : PersistentAccountMap .EVM) : Except String Bool := do
  discard <| almostBEqButNotQuiteEvmYulState s₁ s₂
  pure true

end

def executeTransaction
  (transaction : Transaction)
  (sender : AccountAddress)
  (s : EVM.State)
  (header : BlockHeader)
  : Except EVM.Exception EVM.State
:= do
  let _fuel : ℕ := s.accountMap.find? sender |>.elim ⟨0⟩ (·.balance) |>.toNat

  let (ypState, substate, statusCode, totalGasUsed) ←
    EVM.Υ _fuel
      s.accountMap
      header.baseFeePerGas
      header
      s.genesisBlockHeader
      s.blocks
      transaction
      sender

  let result : EVM.State :=
    { s with
      accountMap := ypState
      totalGasUsedInBlock := s.totalGasUsedInBlock + totalGasUsed.toNat
      transactionReceipts :=
        s.transactionReceipts.push
          ⟨ transaction.type
          , statusCode
          , s.totalGasUsedInBlock + totalGasUsed.toNat
          , bloomFilter substate.joinLogs
          , substate.logSeries
          ⟩
      substate
    }
  pure result

def validateHeaderBeforeTransactions
  (blocks : ProcessedBlocks)
  (header : BlockHeader)
  : Except EVM.Exception ProcessedBlock
:= do
  if header.parentHash = ⟨0⟩ then
    throw <| .BlockException .UNKNOWN_PARENT_ZERO

  let (some parent : Option ProcessedBlock) :=
    blocks.findRev? λ b ↦ b.hash = header.parentHash
    | throw <| .BlockException .UNKNOWN_PARENT

  let P_Hₗ := parent.blockHeader.gasLimit

  let ρ := 2; let τ := P_Hₗ / ρ; let ε := 8
  let νStar :=
    if parent.blockHeader.gasUsed < τ then
      (parent.blockHeader.baseFeePerGas * (τ - parent.blockHeader.gasUsed)) / τ
    else
      (parent.blockHeader.baseFeePerGas * (parent.blockHeader.gasUsed - τ)) / τ
  let ν :=
    if parent.blockHeader.gasUsed < τ then νStar / ε else max (νStar / ε) 1
  let expectedBaseFeePerGas :=
    if parent.blockHeader.gasUsed = τ then parent.blockHeader.baseFeePerGas else
    if parent.blockHeader.gasUsed < τ then parent.blockHeader.baseFeePerGas - ν else
      parent.blockHeader.baseFeePerGas + ν
  if
    header.gasLimit < 5000
      ∨ header.gasLimit ≥ P_Hₗ + P_Hₗ / 1024
      ∨ header.gasLimit ≤ P_Hₗ - P_Hₗ / 1024
  then
    throw <| .BlockException .INVALID_GASLIMIT
  if header.baseFeePerGas ≠ expectedBaseFeePerGas then
    throw <| .BlockException .INVALID_BASEFEE_PER_GAS
  if calcExcessBlobGas parent.blockHeader != header.excessBlobGas then
    throw <| .BlockException .INCORRECT_EXCESS_BLOB_GAS
  pure parent

def validateSetCodeAuthorizationTupleFormat
  (auth : AuthorizationTuple)
  : Except EVM.Exception Unit
:= do
  if !auth.nonceFitsAuthorizationFormat then
    throw <| .TransactionException .TYPE_4_INVALID_AUTHORIZATION_FORMAT
  if !auth.yParityFitsAuthorizationSignature then
    throw <| .TransactionException .TYPE_4_INVALID_AUTHORITY_SIGNATURE
  if !auth.rFitsAuthorizationSignature then
    throw <| .TransactionException .TYPE_4_INVALID_AUTHORITY_SIGNATURE
  if !auth.sFitsAuthorizationSignature then
    throw <| .TransactionException .TYPE_4_INVALID_AUTHORITY_SIGNATURE_S_TOO_HIGH

def validateSetCodeTransactionFormat
  (t : SetCodeTransaction)
  : Except EVM.Exception Unit
:= do
  if t.recipient = none then
    throw <| .TransactionException .TYPE_4_TX_CONTRACT_CREATION
  if t.authorizationList.isEmpty then
    throw <| .TransactionException .TYPE_4_EMPTY_AUTHORIZATION_LIST
  for auth in t.authorizationList do
    validateSetCodeAuthorizationTupleFormat auth

private def normalizeExpectedException (s : String) : String :=
  s.trim

def eip7702ActiveForBlock
  (network : String)
  (header : BlockHeader)
  : Bool
:=
  if network.startsWith "Prague" || network.startsWith "Osaka" then
    true
  else if network.startsWith "CancunToPragueAtTime15k" then
    header.timestamp >= 15000
  else
    false

def validateTransaction
  (σ : AccountMap .EVM)
  (network : String)
  (chainId : ℕ)
  (header : BlockHeader)
  (totalGasUsedInBlock : ℕ)
  (T : Transaction)
  : Except EVM.Exception AccountAddress
:= do
  let H_f := header.baseFeePerGas
  if T.base.gasLimit.toNat + totalGasUsedInBlock > header.gasLimit then
    throw <| .TransactionException .GAS_ALLOWANCE_EXCEEDED
  if T.base.nonce.toNat ≥ 2^64-1 then
    throw <| .TransactionException .NONCE_IS_MAX
  match T with
    | .setCode t =>
      if !eip7702ActiveForBlock network header then
        throw <| .TransactionException .TYPE_4_TX_PRE_FORK
      validateSetCodeTransactionFormat t
    | _ => pure ()

  -- EIP-7702 FIX 1: Add setCode to maxFeePerGas extraction
  let maxFeePerGas :=
    match T with
      | .dynamic t | .blob t | .setCode t => t.maxFeePerGas
      | .legacy t | .access t => t.gasPrice
  if H_f > maxFeePerGas.toNat then
    throw <| .TransactionException .INSUFFICIENT_MAX_FEE_PER_GAS

  let g₀ : ℕ := EVM.intrinsicGas T
  if T.base.gasLimit.toNat < g₀ then
    throw <| .TransactionException .INTRINSIC_GAS_TOO_LOW

  -- EIP-7702 FIX 2: Add priority fee check for setCode
  match T with
    | .dynamic t | .setCode t =>
      if t.maxPriorityFeePerGas > t.maxFeePerGas then
        throw <| .TransactionException .PRIORITY_GREATER_THAN_MAX_FEE_PER_GAS
    | .blob bt => do
      if T.base.recipient = none then
        throw <| .TransactionException .TYPE_3_TX_CONTRACT_CREATION
      if bt.maxFeePerBlobGas.toNat < header.getBlobGasprice then
        .error (.TransactionException .INSUFFICIENT_MAX_FEE_PER_BLOB_GAS)
      if bt.blobVersionedHashes.length > 6 then
        throw <| .TransactionException .TYPE_3_TX_BLOB_COUNT_EXCEEDED
      if bt.blobVersionedHashes.length = 0 then
        throw <| .TransactionException .TYPE_3_TX_ZERO_BLOBS
      if bt.blobVersionedHashes.any (λ h ↦ h[0]? != .some VERSIONED_HASH_VERSION_KZG) then
        throw <| .TransactionException .TYPE_3_TX_INVALID_BLOB_VERSIONED_HASH
    | _ => pure ()

  match T.base.recipient with
    | none => do
      let MAX_CODE_SIZE := 24576
      let MAX_INITCODE_SIZE := 2 * MAX_CODE_SIZE
      if T.base.data.size > MAX_INITCODE_SIZE then
        throw <| .TransactionException .INITCODE_SIZE_EXCEEDED
    | some _ => pure ()

  let some T_RLP := RLP (← (L_X T)) | throw <| .TransactionException .IllFormedRLP

  let r : ℕ := fromByteArrayBigEndian T.base.r
  let s : ℕ := fromByteArrayBigEndian T.base.s
  if 0 ≥ r ∨ r ≥ secp256k1n then throw <| .TransactionException .INVALID_SIGNATURE_VRS
  if 0 ≥ s ∨ s > secp256k1n / 2 then throw <| .TransactionException .INVALID_SIGNATURE_VRS

  -- EIP-7702 FIX 3: Extract yParity for setCode
  let v : ℕ :=
    match T with
      | .legacy t =>
        let w := t.w.toNat
        if w ∈ [27, 28] then
          w - 27
        else
          if w = 35 + chainId * 2 ∨ w = 36 + chainId * 2 then
            (w - 35) % 2
          else
            w
      | .access t | .dynamic t | .blob t | .setCode t => t.yParity.toNat

  if v ∉ [0, 1] then throw <| .TransactionException .INVALID_SIGNATURE_VRS

  let h_T :=
    match T with
      | .legacy _ => ffi.KEC T_RLP
      | _ => ffi.KEC <| ByteArray.mk #[T.type] ++ T_RLP

  let (S_T : AccountAddress) ←
    match ECDSARECOVER h_T (ByteArray.mk #[.ofNat v]) T.base.r T.base.s with
      | .ok s =>
        pure <| Fin.ofNat _ <| fromByteArrayBigEndian <|
          (ffi.KEC s).extract 12 32
      | .error s => throw <| .SenderRecoverError s

  let (senderCode, senderNonce, senderBalance) :=
    match σ.find? S_T with
      | some sender => (sender.code, sender.nonce, sender.balance)
      | none =>
        dbg_trace s!"could not find sender {EvmYul.toHex S_T.toByteArray}"
        (.empty, ⟨0⟩, ⟨0⟩)

  if senderCode ≠ .empty && !isDelegationDesignationCode senderCode then
    throw <| .TransactionException .SENDER_NOT_EOA
  if T.base.nonce < senderNonce then
    throw <| .TransactionException .NONCE_MISMATCH_TOO_LOW
  if T.base.nonce > senderNonce then
    throw <| .TransactionException .NONCE_MISMATCH_TOO_HIGH

  -- EIP-7702 FIX 4: Add cost limit calculations
  let v₀ ← do
    match T with
      | .legacy t | .access t =>
        if t.gasLimit.toNat * t.gasPrice.toNat > 2^256 then
          throw <| .TransactionException .GASLIMIT_PRICE_PRODUCT_OVERFLOW
        pure <| t.gasLimit * t.gasPrice + t.value
      | .dynamic t | .setCode t => pure <|  t.gasLimit * t.maxFeePerGas + t.value
      | .blob t =>
        pure <|
          t.gasLimit * t.maxFeePerGas
          + t.value
          + (UInt256.ofNat (getTotalBlobGas T)) * t.maxFeePerBlobGas
  if v₀ > senderBalance then
    throw <| .TransactionException .INSUFFICIENT_ACCOUNT_FUNDS

  pure S_T

 where
  L_X (T : Transaction) : Except EVM.Exception 𝕋 :=
    let accessEntryRLP : AccountAddress × Array UInt256 → 𝕋
      | ⟨a, s⟩ => .𝕃 [.𝔹 a.toByteArray, .𝕃 (s.map (.𝔹 ∘ UInt256.toByteArray)).toList]
    let accessEntriesRLP (aEs : List (AccountAddress × Array UInt256)) : 𝕋 :=
      .𝕃 (aEs.map accessEntryRLP)
    match T with
      | .legacy t =>
        if t.w.toNat ∈ [27, 28] then
          .ok ∘ .𝕃 ∘ List.map .𝔹 <|
            [ BE t.nonce.toNat, BE t.gasPrice.toNat, BE t.gasLimit.toNat, t.recipient.option .empty AccountAddress.toByteArray, BE t.value.toNat, t.data ]
        else
          if t.w = .ofNat (35 + chainId * 2) ∨ t.w = .ofNat (36 + chainId * 2) then
            .ok ∘ .𝕃 ∘ List.map .𝔹 <|
              [ BE t.nonce.toNat, BE t.gasPrice.toNat, BE t.gasLimit.toNat, t.recipient.option .empty AccountAddress.toByteArray, BE t.value.toNat, t.data, BE chainId, .empty, .empty ]
          else
            throw <| .TransactionException .IllFormedRLP
      | .access t =>
        .ok ∘ .𝕃 <|
          [ .𝔹 (BE t.chainId.toNat), .𝔹 (BE t.nonce.toNat), .𝔹 (BE t.gasPrice.toNat), .𝔹 (BE t.gasLimit.toNat), .𝔹 (t.recipient.option .empty AccountAddress.toByteArray), .𝔹 (BE t.value.toNat), .𝔹 t.data, accessEntriesRLP t.accessList ]
      | .dynamic t =>
        .ok ∘ .𝕃 <|
          [ .𝔹 (BE t.chainId.toNat), .𝔹 (BE t.nonce.toNat), .𝔹 (BE t.maxPriorityFeePerGas.toNat), .𝔹 (BE t.maxFeePerGas.toNat), .𝔹 (BE t.gasLimit.toNat), .𝔹 (t.recipient.option .empty AccountAddress.toByteArray), .𝔹 (BE t.value.toNat), .𝔹 t.data, accessEntriesRLP t.accessList ]
      | .blob t =>
        .ok ∘ .𝕃 <|
          [ .𝔹 (BE t.chainId.toNat), .𝔹 (BE t.nonce.toNat), .𝔹 (BE t.maxPriorityFeePerGas.toNat), .𝔹 (BE t.maxFeePerGas.toNat), .𝔹 (BE t.gasLimit.toNat), .𝔹 (t.recipient.option .empty AccountAddress.toByteArray), .𝔹 (BE t.value.toNat), .𝔹 t.data, accessEntriesRLP t.accessList, .𝔹 (BE t.maxFeePerBlobGas.toNat), .𝕃 (t.blobVersionedHashes.map .𝔹) ]
      -- EIP-7702 FIX 5: Append the authorization list mapping to the RLP encoding array
      | .setCode t =>
        .ok ∘ .𝕃 <|
          [ .𝔹 (BE t.chainId.toNat)
          , .𝔹 (BE t.nonce.toNat)
          , .𝔹 (BE t.maxPriorityFeePerGas.toNat)
          , .𝔹 (BE t.maxFeePerGas.toNat)
          , .𝔹 (BE t.gasLimit.toNat)
          , .𝔹 (t.recipient.option .empty AccountAddress.toByteArray)
          , .𝔹 (BE t.value.toNat)
          , .𝔹 t.data
          , accessEntriesRLP t.accessList
          , .𝕃 (t.authorizationList.map (λ auth ↦
              .𝕃 [ .𝔹 (if auth.chainId.toNat = 0 then .empty else BE auth.chainId.toNat)
                 , .𝔹 auth.address.toByteArray
                 , .𝔹 (if auth.nonce.toNat = 0 then .empty else BE auth.nonce.toNat)
                 , .𝔹 (BE auth.yParity.toNat)
                 , .𝔹 auth.r
                 , .𝔹 auth.s
                 ]
            ))
          ]

def validateBlock
  (state : EVM.State)
  (parentHeader : BlockHeader)
  (block : DeserializedBlock)
  : Except EVM.Exception Unit
:= do

  let MAX_BLOB_GAS_PER_BLOCK := 786432
  let blobGasUsed ← block.transactions.array.foldlM (init := 0) λ blobSum t ↦ do
    let blobSum := blobSum + getTotalBlobGas t
    if blobSum > MAX_BLOB_GAS_PER_BLOCK then
      throw <| .TransactionException .TYPE_3_TX_MAX_BLOB_GAS_ALLOWANCE_EXCEEDED
    pure blobSum

  if state.totalGasUsedInBlock ≠ block.blockHeader.gasUsed then
    throw <| .BlockException .INVALID_GAS_USED
  if block.blockHeader.timestamp ≤ parentHeader.timestamp then
    throw <| .BlockException .INVALID_BLOCK_TIMESTAMP_OLDER_THAN_PARENT
  if block.blockHeader.number ≠ parentHeader.number + 1 then
    throw <| .BlockException .INVALID_BLOCK_NUMBER
  if block.blockHeader.extraData.size > 32 then
    throw <| .BlockException .EXTRA_DATA_TOO_BIG
  if block.blockHeader.gasLimit > 0x7fffffffffffffff then
    throw <| .BlockException .GASLIMIT_TOO_BIG
  if block.blockHeader.difficulty != 0 then
    throw <| .BlockException .IMPORT_IMPOSSIBLE_DIFFICULTY_OVER_PARIS
  if
    0x1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347
      != block.blockHeader.ommersHash.toNat
  then
    throw <| .BlockException .IMPORT_IMPOSSIBLE_UNCLES_OVER_PARIS

  if blobGasUsed != block.blockHeader.blobGasUsed.toNat then
      throw <| .BlockException .INCORRECT_BLOB_GAS_USED

  if blobGasUsed > MAX_BLOB_GAS_PER_BLOCK then
    throw <| .BlockException .BLOB_GAS_USED_ABOVE_LIMIT

  if block.withdrawals.trieRoot ≠ block.blockHeader.withdrawalsRoot then
    throw <| .BlockException .INVALID_WITHDRAWALS_ROOT

  let computedStateHash : UInt256 :=
    stateTrieRoot state.accountMap.toPersistentAccountMap
    |>.option 0 fromByteArrayBigEndian
    |> .ofNat
  if block.blockHeader.stateRoot ≠ computedStateHash then
    throw <| .BlockException .INVALID_STATE_ROOT

  let expectedBloom := block.blockHeader.logsBloom
  let actualBloom := bloomFilter state.substate.joinLogs
  if expectedBloom ≠ actualBloom then
    throw <| .BlockException .INVALID_LOG_BLOOM
  if block.transactions.trieRoot ≠ block.blockHeader.transRoot then
    throw <| .BlockException .INVALID_TRANSACTIONS_ROOT

  let receiptsRoot :=
    TransactionReceipt.computeTrieRoot <|
      state.transactionReceipts.map TransactionReceipt.toTrieValue
  if receiptsRoot ≠ some block.blockHeader.receiptRoot then
    throw <| .BlockException .INVALID_RECEIPTS_ROOT

  pure ()

def deserializeRawBlock (rawBlock : RawBlock)
  : Except EVM.Exception DeserializedBlock
:= do
  let (blockHash, blockHeader, transactions, withdrawals) ← deserializeBlock rawBlock.rlp
  pure <| .mk blockHash blockHeader transactions withdrawals rawBlock.exception

def processBlocks
  (pre : Pre)
  (blocks : RawBlocks)
  (genesisRLP : ByteArray)
  (network : String)
  : Except EVM.Exception EVM.State
:= do
  let (genesisHash, genesisBlockHeader, _) ← deserializeBlock genesisRLP
  let state₀ :=
    { pre.toEVMState with
        genesisBlockHeader := genesisBlockHeader
        blocks :=
          #[
            ⟨ genesisHash
            , genesisBlockHeader
            , PersistentAccountMap.toAccountMap pre
            ⟩
          ]
    }
  let state ←
    blocks.foldlM (init := state₀)
      λ accState rawBlock ↦ do
        try
          let block ← deserializeRawBlock rawBlock
          let parent ←
            validateHeaderBeforeTransactions accState.blocks block.blockHeader
          let accState ← processBlock {accState with accountMap := parent.σ} block
          validateBlock accState parent.blockHeader block
          if ¬block.exception.isEmpty then
            throw <| .MissedExpectedException block.exception
          pure
            { accState with
                blocks :=
                  accState.blocks.push
                    ⟨block.hash, block.blockHeader, accState.accountMap⟩
            }
        catch e =>
          match e with
            | .MissedExpectedException _  => throw e
            | _ =>
              let actual := normalizeExpectedException (repr e).pretty
              let matchesExpected :=
                rawBlock.exception.any fun expected =>
                  let expected := normalizeExpectedException expected
                  expected == actual || expected.endsWith actual || actual.endsWith expected
              if matchesExpected then
                pure accState
              else
                throw e
  pure state
 where
  processBlock
    (s₀ : EVM.State)
    (block : DeserializedBlock)
    : Except EVM.Exception EVM.State
  := do
    let BLOCK_HASH_STORAGE_ADDRESS : AccountAddress :=
      0x0000F90827F1C53A10CB7A02335B175320002935
    let BEACON_ROOTS_ADDRESS : AccountAddress :=
      0x000F3df6D732807Ef1319fB7B8bB8522d0Beac02
    let SYSTEM_ADDRESS : AccountAddress :=
      0xfffffffffffffffffffffffffffffffffffffffe
    let runSystemCall
      (state : EVM.State)
      (target : AccountAddress)
      (input : ByteArray)
      : Except EVM.Exception EVM.State := do
      match state.accountMap.find? target with
        | none => pure state
        | some account =>
          let systemCallResult :=
            EVM.Θ (2^14)
              []
              .empty
              state.genesisBlockHeader
              state.blocks
              state.accountMap
              state.accountMap
              default
              SYSTEM_ADDRESS
              SYSTEM_ADDRESS
              target
              (.Code account.code)
              ⟨30000000⟩
              ⟨0xe8d4a51000⟩
              ⟨0⟩
              ⟨0⟩
              input
              0
              block.blockHeader
              true
          let σ ←
            match systemCallResult with
              | .ok (_, σ, _, _, _, _) => pure σ
              | .error e => throw <| .ExecutionException e
          pure { state with accountMap := σ }

    let parentHashBE := BE block.blockHeader.parentHash.toNat
    let parentHashBytes : ByteArray :=
      ffi.ByteArray.zeroes ⟨32 - parentHashBE.size⟩ ++ parentHashBE

    let s ←
      runSystemCall s₀ BLOCK_HASH_STORAGE_ADDRESS parentHashBytes

    let s ← do
      runSystemCall s BEACON_ROOTS_ADDRESS block.blockHeader.parentBeaconBlockRoot

    let s ←
      block.transactions.array.foldlM
        (λ s' trans ↦ do
          let S_T ←
            validateTransaction
              s'.accountMap
              network
              chainId
              block.blockHeader
              s'.totalGasUsedInBlock
              trans
          executeTransaction trans S_T s' block.blockHeader
        )
        { s with totalGasUsedInBlock := 0, transactionReceipts := .empty }

    let σ := applyWithdrawals s.accountMap block.withdrawals.array

    pure { s with accountMap := σ }

def preImpliesPost (entry : TestEntry)
  : Except EVM.Exception (Option (PersistentAccountMap .EVM))
:= do
    let resultState ← processBlocks entry.pre entry.blocks entry.genesisRLP entry.network
    let lastAccountMap :=
      resultState.blocks.findRev? (·.hash == entry.lastblockhash)
      |>.option resultState.accountMap ProcessedBlock.σ
    let result : PersistentAccountMap .EVM :=
      lastAccountMap.foldl
        (λ r addr ⟨⟨nonce, balance, storage, code⟩, _, _⟩ ↦ r.insert addr ⟨nonce, balance, storage, code⟩) default
    let persistentAccountMap := resultState.accountMap.toPersistentAccountMap
    match entry.postState with
      | .Map post =>
        match almostBEqButNotQuite post result with
          | .error e =>
            dbg_trace e
            pure (.some persistentAccountMap)
          | .ok _ => pure .none
      | .Hash h =>
        if stateTrieRoot persistentAccountMap ≠ h then
          dbg_trace "state hash mismatch"
          pure (.some persistentAccountMap)
        else
          pure .none

instance (priority := high) : Repr (PersistentAccountMap .EVM) := ⟨λ m _ ↦
  Id.run do
    let mut result := ""
    for (k, v) in m do
      result := result ++ s!"\nAccount[...{(EvmYul.toHex k.toByteArray)}]\n"
      result := result ++ s!"balance: {v.balance}\nnonce: {v.nonce}\nstorage: \n"
      for (sk, sv) in v.storage do
        result := result ++ s!"{sk} → {sv}\n"
    return result⟩

def processTest (entry : TestEntry) (isTimed : Option (Nat × TestId) := .none) (verbose := true) : IO TestResult := do
  let tα ← if isTimed.isSome then IO.monoMsNow else pure 0
  let result := preImpliesPost entry
  let tω ← if isTimed.isSome then IO.monoMsNow else pure 0
  if let .some (thread, filepath, testname) := isTimed then
    IO.eprint s!"#{if thread / 10 == 1 then "" else " "}{thread} "
    IO.eprint s!"{testname} FROM {System.FilePath.mk (filepath.components.drop 3 |>.intersperse "/" |>.foldl (·++·) "")} "
    IO.eprintln s!"took: {(tω - tα).toFloat / 1000.0}s"
  pure <|
    match result with
    | .error err => .mkFailed s!"{repr err}"
    | .ok result => errorF <$> result
  where discardError : PersistentAccountMap .EVM → String := λ _ ↦ "ERROR."
        verboseError : PersistentAccountMap .EVM → String := λ σ ↦
          match entry.postState with
            | .Map post =>
              let (postSubActual, actualSubPost) := storageΔ post σ
              s!"\npost / actual: {repr postSubActual} \nactual / post: {repr actualSubPost}"
            | .Hash h =>
              s!"\npost: {EvmYul.toHex h} \nactual: {EvmYul.toHex <$> stateTrieRoot σ}"
        errorF := if verbose then verboseError else discardError

def processTests (tests : Array TestId) (isTimed : Option Nat := .none) :
                 IO (Array TestId × Array (TestId × TestResult)) := do
  let mut discarded : Array TestId := .empty
  let mut results : Array (TestId × TestResult) := .empty
  for testId@(path, testName) in tests do
    let file ← Lean.Json.fromFile path
    let test := Except.mapError Conform.Exception.CannotParse <| file.getObjValAs? TestEntry testName
    match test with
    | .error _ => IO.eprintln s!"Cannot parse: {testId}"
                  discarded := discarded.push testId
    | .ok test => if test.network.startsWith "Cancun" || test.network.startsWith "Prague"
                  then results := results.push (testId, ←processTest test <| isTimed <&> (·, testId))
  return (discarded, results)

end Conform

end EvmYul
