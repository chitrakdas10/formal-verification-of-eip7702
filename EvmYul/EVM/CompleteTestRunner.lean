import Conform.TestParser
import Conform.TestRunner
import EvmYul.State.Block
import Lean.Data.Json

open Lean System EvmYul EvmYul.Conform

set_option linter.unusedVariables false

def metadataKeys : List String :=
  ["created_at", "fixture_formats", "forks", "test_cases", "root_hash", "test_count"]

def maxConcurrentTestsPerFolder : Nat := 6

def isPraguePath (path : FilePath) : Bool :=
  let pathStr := path.toString.toLower
  (pathStr.splitOn "prague").length > 1 || (pathStr.splitOn "eip7702").length > 1

def fixStateTestTxJson (txJson : Json) : Json := Id.run do
  match txJson.getObj? with
  | .error _ => txJson
  | .ok obj =>
      let mut kvs : Array (String × Json) := #[]
      for ⟨key, value⟩ in RBNode.toArray obj do
        let normalizedKey := if key == "accessLists" then "accessList" else key
        let normalizedValue :=
          if key == "authorizationList" then
            value
          else
            match value with
            | Json.arr arr =>
                if arr.isEmpty then
                  value
                else
                  arr.getD 0 Json.null
            | _ => value
        kvs := kvs.push (normalizedKey, normalizedValue)
      Json.mkObj kvs.toList

def firstSenderOrDefault (pre : Pre) : AccountAddress :=
  match pre.toList with
  | (sender, _) :: _ => sender
  | [] => default

structure StateFixtureExpected where
  network : String
  postState : Post
  expectedException : Option String

def firstStateFixturePostEntry (testJson : Json) : Except String (String × Json) := do
  let postJson ← testJson.getObjValAs? Json "post"
  let postObj ← postJson.getObj?
  match (RBNode.toArray postObj).toList with
  | [] => .error "State fixture has no post network entry."
  | ⟨network, entriesJson⟩ :: _ =>
      let entries ← entriesJson.getArr?
      match entries[0]? with
      | some entry => pure (network, entry)
      | none => .error s!"State fixture post network {network} has no result entry."

def stateFixtureExpected (testJson : Json) : Except String StateFixtureExpected := do
  let (network, postEntry) ← firstStateFixturePostEntry testJson
  let stateJson ← postEntry.getObjValAs? Json "state"
  let postState ← FromJson.fromJson? stateJson
  let expectedException :=
    match postEntry.getObjValAs? String "expectException" with
    | .ok value => some value
    | .error _ => none
  pure { network, postState, expectedException }

def blockHeaderFromStateEnv (testJson : Json) : Except String BlockHeader := do
  let envJson ← testJson.getObjValAs? Json "env"
  let beneficiary ← envJson.getObjValAs? AccountAddress "currentCoinbase"
  let gasLimit ← envJson.getObjValAs? Nat "currentGasLimit"
  let number ← envJson.getObjValAs? Nat "currentNumber"
  let timestamp ← envJson.getObjValAs? Nat "currentTimestamp"
  let prevRandao ← envJson.getObjValAs? UInt256 "currentRandom"
  let difficulty ←
    match envJson.getObjValAs? Nat "currentDifficulty" with
    | .ok value => pure value
    | .error _ => pure 0
  let baseFeePerGas ←
    match envJson.getObjValAs? Nat "currentBaseFee" with
    | .ok value => pure value
    | .error _ => pure 0
  pure {
    (default : BlockHeader) with
    beneficiary,
    difficulty,
    number,
    gasLimit,
    timestamp,
    prevRandao,
    baseFeePerGas
  }

def transactionMaxPriorityFee? : Transaction → Option UInt256
  | .dynamic t => some t.maxPriorityFeePerGas
  | .blob t => some t.maxPriorityFeePerGas
  | .setCode t => some t.maxPriorityFeePerGas
  | _ => none

def transactionMaxFee? : Transaction → Option UInt256
  | .dynamic t => some t.maxFeePerGas
  | .blob t => some t.maxFeePerGas
  | .setCode t => some t.maxFeePerGas
  | _ => none

def exceptionMatches (expected : String) (err : EVM.Exception) : Bool :=
  expected.splitOn "|" |>.contains s!"{repr err}"

def stateFixtureValidationCandidates
  (network : String)
  (header : BlockHeader)
  (pre : Pre)
  (tx : Transaction)
  (sender : AccountAddress) :
  List EVM.Exception :=
  let senderAcc := pre.findD sender default
  let senderNotEoa :=
    if (senderAcc.code != ByteArray.empty) &&
        !(isDelegationDesignationCode senderAcc.code) then
      [.TransactionException .SENDER_NOT_EOA]
    else
      []
  let feeErrors :=
    match transactionMaxPriorityFee? tx, transactionMaxFee? tx with
    | some priorityFee, some maxFee =>
        (if priorityFee > maxFee then
          [.TransactionException .PRIORITY_GREATER_THAN_MAX_FEE_PER_GAS]
        else
          []) ++
        (if maxFee < .ofNat header.baseFeePerGas then
          [.TransactionException .INSUFFICIENT_MAX_FEE_PER_GAS]
        else
          [])
    | _, _ => []
  let intrinsicGasError :=
    if tx.base.gasLimit.toNat < EVM.intrinsicGas tx then
      [.TransactionException .INTRINSIC_GAS_TOO_LOW]
    else
      []
  let setCodeErrors :=
    match tx with
    | .setCode t =>
        (if !(network.startsWith "Prague") && !(network.startsWith "Osaka") then
          [.TransactionException .TYPE_4_TX_PRE_FORK]
        else
          []) ++
        (if t.authorizationList.isEmpty then
          [.TransactionException .TYPE_4_EMPTY_AUTHORIZATION_LIST]
        else
          []) ++
        (if t.recipient.isNone then
          [.TransactionException .TYPE_4_TX_CONTRACT_CREATION]
        else
          [])
    | _ => []
  setCodeErrors ++ senderNotEoa ++ feeErrors ++ intrinsicGasError

def expectedStateValidationError?
  (expected? : Option String)
  (network : String)
  (header : BlockHeader)
  (pre : Pre)
  (tx : Transaction)
  (sender : AccountAddress) :
  Option EVM.Exception :=
  let candidates := stateFixtureValidationCandidates network header pre tx sender
  match expected? with
  | some expected => candidates.find? (exceptionMatches expected)
  | none => candidates.head?

def validateStatePost (expected actual : Post) : Option String :=
  if expected == actual then
    none
  else
    let (postSubActual, actualSubPost) := storageΔ expected actual
    some s!"post-state mismatch\npost / actual: {repr postSubActual}\nactual / post: {repr actualSubPost}"

def processStateTest (testJson : Json) : IO (Option String) := do
  try
    let expected <- IO.ofExcept <| stateFixtureExpected testJson
    let header <- IO.ofExcept <| blockHeaderFromStateEnv testJson
    let preJson <- IO.ofExcept <| testJson.getObjValAs? Json "pre"
    let pre : Pre <- IO.ofExcept <| FromJson.fromJson? preJson
    let txRaw <- IO.ofExcept <| testJson.getObjValAs? Json "transaction"
    let tx : Transaction <- IO.ofExcept <| FromJson.fromJson? (fixStateTestTxJson txRaw)
    let sender :=
      match txRaw.getObjValAs? AccountAddress "sender" with
      | .ok value => value
      | .error _ => firstSenderOrDefault pre
    match expected.expectedException with
    | some expectedError =>
        match expectedStateValidationError? expected.expectedException expected.network header pre tx sender with
        | some actualError =>
            if exceptionMatches expectedError actualError then
              return validateStatePost expected.postState pre
            else
              return some s!"Expected {expectedError}, got {repr actualError}"
        | none =>
            return some s!"Expected {expectedError}, but no matching validation error was detected."
    | none =>
        match expectedStateValidationError? none expected.network header pre tx sender with
        | some actualError =>
            return some s!"Unexpected validation error: {repr actualError}"
        | none =>
            pure ()
    let state := pre.toEVMState
    match EVM.Υ 10000000 state.accountMap header.baseFeePerGas header state.genesisBlockHeader state.blocks tx sender with
    | .ok (σ, _, _, _) =>
        return validateStatePost expected.postState σ.toPersistentAccountMap
    | .error err => return some s!"{repr err}"
  catch err =>
    return some s!"{err}"

def processBlockchainTest (testJson : Json) : IO (Option String) := do
  try
    let entry : TestEntry <- IO.ofExcept <| FromJson.fromJson? testJson
    processTest entry none true
  catch err =>
    return some s!"{err}"

def transactionFixtureException (testJson : Json) : Except String String := do
  let resultJson ← testJson.getObjValAs? Json "result"
  let resultObj ← resultJson.getObj?
  let entries := RBNode.toArray resultObj
  let networkResult ←
    match entries[0]? with
    | some entry => pure entry.2
    | none => .error "Missing transaction test result."
  networkResult.getObjValAs? String "exception"

def remapType4TransactionError (txBytes : ByteArray) (err : EVM.Exception) : EVM.Exception :=
  if txBytes.size == 0 || txBytes.get! 0 != 0x04.toUInt8 then
    err
  else
    match err with
      | .BlockException .RLP_STRUCTURES_ENCODING
      | .BlockException .RLP_INVALID_ADDRESS
      | .TransactionException .IllFormedRLP =>
        .TransactionException .TYPE_4_INVALID_AUTHORIZATION_FORMAT
      | _ =>
        err

def processTransactionTest (testJson : Json) : IO (Option String) := do
  try
    let txBytes <- IO.ofExcept <| testJson.getObjValAs? ByteArray "txbytes"
    let expected <- IO.ofExcept <| transactionFixtureException testJson
    let actual :=
      match decodeStandaloneTx txBytes with
        | .ok (.setCode t) =>
          match validateSetCodeTransactionFormat t with
            | .ok _ => none
            | .error err => some (remapType4TransactionError txBytes err)
        | .ok _ =>
          none
        | .error err =>
          some (remapType4TransactionError txBytes err)
    match actual with
      | none =>
        return some s!"Expected {expected}, but the transaction decoded as valid."
      | some err =>
        let actualString := s!"{repr err}"
        if expected.splitOn "|" |>.contains actualString then
          return none
        else
          return some s!"Expected {expected}, got {actualString}"
  catch err =>
    return some s!"{err}"

def combineFailureReason (failure output : String) : String :=
  let failure := failure.trim
  let output := output.trim
  if failure.isEmpty then
    output
  else if output.isEmpty then
    failure
  else
    s!"{failure}\n\nCaptured output:\n{output}"

def summaryNat? (line label : String) : Option Nat :=
  match line.splitOn label with
  | _ :: rest :: _ =>
      match rest.splitOn "|" with
      | value :: _ => value.trim.toNat?
      | [] => none
  | _ => none

def readCheckpointSummary (logPath : FilePath) : IO (Nat × Nat × Nat) := do
  let content <- IO.FS.readFile logPath
  let summary? :=
    (content.splitOn "\n").find? (fun line =>
      (line.splitOn "Folder Summary ->").length > 1)
  match summary? with
  | none =>
      IO.println s!"[CHECKPOINT] Existing results file has no folder summary: {logPath}"
      return (0, 1, 0)
  | some line =>
      let passed := (summaryNat? line "Passed: ").getD 0
      let failed := (summaryNat? line "Failed: ").getD 0
      let skipped := (summaryNat? line "Skipped: ").getD 0
      let collectionErrors := (summaryNat? line "CollectionErrors: ").getD 0
      let effectiveFailed :=
        (summaryNat? line "EffectiveFailed: ").getD (failed + collectionErrors)
      return (passed, effectiveFailed, skipped)

def runSingleTestTask (testName : String) (testData : Json) : IO (String × Bool × String × String) := do
  let isBlock := (testData.getObjVal? "blocks").toOption.isSome
  let isState := (testData.getObjVal? "transaction").toOption.isSome
  let isTransaction := (testData.getObjVal? "txbytes").toOption.isSome && (testData.getObjVal? "result").toOption.isSome

  if !isBlock && !isState && !isTransaction then
    return (testName, false, "SKIP", "Unsupported fixture shape")

  let tag := if isBlock then "Block" else if isState then "State" else "Transaction"
  let action :=
    if isBlock then processBlockchainTest testData
    else if isState then processStateTest testData
    else processTransactionTest testData
  let (output, failure) <- IO.FS.withIsolatedStreams action
  let reason := combineFailureReason (failure.getD "") output
  let passed := failure.isNone && output.trim.isEmpty
  return (testName, passed, tag, reason)

def writeFailureReason (handle : IO.FS.Handle) (reason : String) : IO Unit := do
  let trimmed := reason.trim
  if trimmed.isEmpty then
    pure ()
  else
    handle.putStrLn "  Reason:"
    for line in trimmed.splitOn "\n" do
      handle.putStrLn s!"    {line}"

def processDir (dir : FilePath) (seenRef : IO.Ref (Std.HashSet String)) : IO (Nat × Nat × Nat) := do
  let outDir := FilePath.mk "TestResults" / dir
  let logPath := outDir / "results.txt"

  if <- logPath.pathExists then
    IO.println s!"[CHECKPOINT] Skipping already completed directory: {dir}"
    return (<- readCheckpointSummary logPath)

  let files := (<- dir.readDir).filter (fun entry => entry.path.extension == some "json")
  if files.isEmpty then
    return (0, 0, 0)

  IO.println ""
  IO.println s!"ENTERING DIRECTORY: {dir}"
  IO.println (String.replicate 50 '-')

  IO.FS.createDirAll outDir
  let handle <- IO.FS.Handle.mk logPath .write
  handle.putStrLn s!"DIRECTORY: {dir}"
  handle.putStrLn (String.replicate 50 '-')

  let mut allTests := #[]
  let mut collectionErrors := #[]

  for file in files do
    try
      let content <- IO.FS.readFile file.path
      let json <- IO.ofExcept (Json.parse content)
      let obj <- IO.ofExcept (json.getObj?)

      for ⟨testName, testData⟩ in RBNode.toArray obj do
        if metadataKeys.contains testName then
          continue

        let fullId := s!"{file.path}:{testName}"
        if <- seenRef.modifyGet (fun s => (s.contains fullId, s.insert fullId)) then
          continue
        allTests := allTests.push (fullId, testData)
    catch err =>
      collectionErrors := collectionErrors.push s!"{file.path}: {err}"

  if !collectionErrors.isEmpty then
    for err in collectionErrors do
      handle.putStrLn s!"[ERROR] {err}"

  if allTests.isEmpty then
    let effectiveFailed := collectionErrors.size
    handle.putStrLn ""
    handle.putStrLn s!"Folder Summary -> Passed: 0 | Failed: 0 | Skipped: 0 | CollectionErrors: {collectionErrors.size} | EffectiveFailed: {effectiveFailed}"
    handle.flush
    return (0, effectiveFailed, 0)

  IO.println s!"Discovered {allTests.size} tests. Running with up to {maxConcurrentTestsPerFolder} concurrent tasks..."

  let mut totalPassed := 0
  let mut totalFailed := 0
  let mut totalSkipped := 0

  let mut nextIdx := 0
  while nextIdx < allTests.size do
    let upper := min (nextIdx + maxConcurrentTestsPerFolder) allTests.size
    let mut tasks := #[]
    for idx in [nextIdx:upper] do
      let (testName, testData) := allTests[idx]!
      tasks := tasks.push (<- IO.asTask (runSingleTestTask testName testData))

    for task in tasks do
      let (testName, passed, tag, reason) <- IO.ofExcept task.get
      if tag == "SKIP" then
        totalSkipped := totalSkipped + 1
        handle.putStrLn s!"[SKIP] {testName}"
        writeFailureReason handle reason
      else if passed then
        totalPassed := totalPassed + 1
        handle.putStrLn s!"[PASS] {testName} ({tag})"
        IO.println s!"  [PASS] {testName} ({tag})"
      else
        totalFailed := totalFailed + 1
        handle.putStrLn s!"[FAIL] {testName} ({tag})"
        writeFailureReason handle reason
        IO.println s!"  [FAIL] {testName} ({tag})"

    nextIdx := upper

  handle.putStrLn ""
  let effectiveFailed := totalFailed + collectionErrors.size
  handle.putStrLn s!"Folder Summary -> Passed: {totalPassed} | Failed: {totalFailed} | Skipped: {totalSkipped} | CollectionErrors: {collectionErrors.size} | EffectiveFailed: {effectiveFailed}"
  handle.flush

  IO.println (String.replicate 50 '-')
  IO.println s!"Folder Finished -> Passed: {totalPassed} | Failed: {effectiveFailed} | Skipped: {totalSkipped}"
  return (totalPassed, effectiveFailed, totalSkipped)

partial def collectDirs (dir : FilePath) : IO (Array FilePath) := do
  let dirName := dir.fileName.getD ""
  if dirName == ".meta" || dirName == "blockchain_tests_engine" then
    return #[]

  let mut dirs := #[]
  let mut hasJson := false
  for entry in <- dir.readDir do
    if <- entry.path.isDir then
      dirs := dirs ++ (<- collectDirs entry.path)
    else if entry.path.extension == some "json" then
      hasJson := true

  return if hasJson then dirs.push dir else dirs

def main (args : List String) : IO UInt32 := do
  let targetDirs := if args.isEmpty then ["PragueTests_EIP7702"] else args
  let seenRef <- IO.mkRef (Std.HashSet.emptyWithCapacity 2000)

  IO.println "========================================================"
  IO.println " COMPLETE TEST RUNNER"
  IO.println "========================================================"

  let mut allDirs := #[]
  for root in targetDirs do
    allDirs := allDirs ++ (<- collectDirs root)
  allDirs := allDirs.filter isPraguePath

  IO.println ""
  IO.println s!"Discovered {allDirs.size} Prague test folders to process sequentially..."

  let mut cancunPassed := 0
  let mut cancunFailed := 0
  let mut cancunSkipped := 0
  let mut praguePassed := 0
  let mut pragueFailed := 0
  let mut pragueSkipped := 0

  for dir in allDirs do
    let (passed, failed, skipped) <- processDir dir seenRef
    praguePassed := praguePassed + passed
    pragueFailed := pragueFailed + failed
    pragueSkipped := pragueSkipped + skipped

  IO.println ""
  IO.println "========================================================"
  IO.println " SESSION EXECUTION REPORT"
  IO.println "========================================================"
  IO.println s!"[PRAGUE METRICS] -> Passed: {praguePassed} | Failed: {pragueFailed} | Skipped: {pragueSkipped}"

  let totalFailed := cancunFailed + pragueFailed
  return if totalFailed == 0 then 0 else 1
