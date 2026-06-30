# Complete Test Runner Documentation

This file explains what `EvmYul/EVM/CompleteTestRunner.lean` does, what its
recorded results mean, and what should not be claimed from those results.

## Purpose

`CompleteTestRunner.lean` is an executable validation runner for the EIP-7702
fixture corpus stored under `PragueTests_EIP7702/`. It is used to run
transaction tests, state tests, and blockchain tests against the Lean model and
write per-folder result logs.

The runner is test infrastructure. It is not a formal proof. The Lean
correctness-property files provide the formal verification results; the runner
provides empirical validation against external fixtures.

## How to run it

From the repository root:

```powershell
lake build complete_test_runner
lake exe complete_test_runner PragueTests_EIP7702
```

The runner writes result files under:

```text
TestResults/
```

The recorded result folder in this repository is named:

```text
TestResultsPrague/
```

That folder was renamed from `TestResults/` for clarity.

## Fixture discovery

The runner recursively searches the selected fixture root for directories that
contain JSON files. It ignores `.meta` and `blockchain_tests_engine`
directories.

The runner then keeps directories whose path contains `prague` or `eip7702`.
This means the recorded corpus includes:

- Prague-specific EIP-7702 fixtures;
- Cancun-to-Prague transition fixtures;
- Osaka-labeled EIP-7702 fixtures that appear inside the same Prague EIP-7702
  fixture corpus.

For this reason, the recorded results must separate Prague-scope failures from
Osaka-specific failures.

## Test kinds

Each top-level JSON test entry is classified by shape:

- entries with `blocks` are treated as blockchain tests;
- entries with `transaction` are treated as state tests;
- entries with `txbytes` and `result` are treated as transaction tests;
- unsupported shapes are recorded as skipped, not passed.

Metadata keys such as `created_at`, `fixture_formats`, `forks`,
`test_cases`, `root_hash`, and `test_count` are ignored as metadata.

## What is checked

### Transaction tests

Transaction tests decode the fixture `txbytes`, compute the actual decoding or
validation result, and compare it against the expected fixture exception.

A transaction test passes only when the actual exception matches one of the
expected exception strings. If the transaction decodes as valid when an
exception is expected, the test fails.

### State tests

State tests parse the fixture environment, pre-state, transaction, and expected
post-state entry. For valid transactions, the runner executes `EVM.Υ` and
compares the resulting persistent account map against the expected fixture
post-state.

For expected validation errors, the runner checks a set of modeled validation
conditions and compares the expected post-state against the pre-state.

State tests therefore check the account-level post-state represented in the
fixture. They should not be described as full receipt/log/gas conformance tests.

### Blockchain tests

Blockchain tests are parsed as `Conform.TestParser.TestEntry` values and run
through `Conform.TestRunner.processTest`.

That path executes blocks, validates block-level conditions, and compares
post-state information. The blockchain validation includes checks such as gas
used, state root, log bloom, transaction root, and receipt root.

## Error handling

The runner does not count parser errors, missing files, unsupported fixture
shapes, or execution exceptions as passes.

The result categories are:

- `[PASS]`: the selected comparison succeeded;
- `[FAIL]`: the fixture was parsed and executed/checked, but the comparison or
  execution result failed;
- `[SKIP]`: the fixture shape was unsupported;
- `[ERROR]`: the fixture file could not be read or parsed during collection.

Collection errors are included in `EffectiveFailed` in each folder summary.

## Checkpoint behavior

If a folder already contains a `results.txt` file, the runner treats it as a
checkpoint and reads its summary instead of rerunning that folder.

For a fresh reproducibility run, use an empty output folder or move the old
`TestResults/` folder before running the executable again.

## Recorded result summary

The recorded folder `TestResultsPrague/` contains:

```text
Passed: 3130
Semantic failures: 32
Collection errors: 4
Skipped: 0
Executed semantic cases: 3162
```

All recorded semantic failures are in Osaka-specific precompile fixtures. The
recorded results contain no Prague-specific semantic execution failure.

The four collection errors are missing fixture files and should be reported
separately from semantic execution failures.

Details are summarized in:

```text
test_failures_summary.txt
```

## Safe interpretation

The recorded tests support the following claim:

```text
The executable validation ran the EIP-7702 fixture corpus and compared
transaction-format expectations, state-test post-state maps, and blockchain-test
validation results against the Lean model. The recorded result contains 3130
passing semantic cases, 32 semantic failures, and 4 collection errors. The
semantic failures are confined to Osaka-specific precompile fixtures, while no
Prague-specific semantic execution failure is recorded.
```

The recorded tests do not prove:

- full Ethereum correctness;
- full EVM correctness;
- full EIP-7702 correctness;
- cryptographic primitive correctness;
- parser correctness;
- full gas-accounting correctness for every execution path;
- full receipt/log/gas conformance for state tests.

