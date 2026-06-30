# Formal Verification of EIP-7702

Lean 4 artifacts for modeling, testing, and proving selected transaction-level
properties of EIP-7702.

## Overview

This repository extends a Lean-based executable EVM/Yul model with selected
EIP-7702 set-code transaction behavior.  The development focuses on the parts
of EIP-7702 that affect transaction-level execution:

- authorization-list processing;
- persistence of authorization effects across failed or reverted execution;
- execution-time delegation resolution.

The repository contains two kinds of evidence.  First, it contains
Lean-checked correctness-property files for selected EIP-7702 rules.  Second,
it contains an executable Prague EIP-7702 test runner and recorded fixture
results.  These two forms of evidence are complementary: the proofs establish
selected scoped properties over the Lean model, while the fixture runs validate
concrete execution paths.

The repository does not claim complete verification of Ethereum, the full EVM,
all EIP-7702 rules, or any production execution client.

## Repository Contents

At the top level, the repository is organized as follows:

```text
.
|-- .github/                                      # GitHub workflow configuration
|-- Conform/                                      # Ethereum fixture parsing and test support
|-- EthereumTests/                                # Ethereum execution-test submodule
|-- EvmYul/                                       # Main Lean EVM/Yul model and extensions
|-- PragueTests_EIP7702/                          # Prague EIP-7702 fixture corpus
|-- TestResultsPrague/                            # Recorded Prague EIP-7702 test output
|-- complete_test_runner_documentation.md         # Test runner behavior and interpretation
|-- correctness_properties_scope_and_verification_status.txt
|                                                 # Scope and status of the proof files
|-- test_failures_summary.txt                     # Summary of non-passing recorded tests
|-- EvmYul.lean                                   # Top-level Lean import for EvmYul
|-- SpongeHash.lean                               # Top-level Lean import for sponge hash support
|-- lakefile.lean                                 # Lake package configuration
|-- lake-manifest.json                            # Lake dependency manifest
|-- lean-toolchain                                # Pinned Lean toolchain
|-- shell.nix                                     # Nix development shell
|-- openssl.cnf                                   # OpenSSL configuration used by tooling
`-- license.txt                                   # License text
```

## Main Lean Components

### `EvmYul/`

`EvmYul/` contains the executable Lean model and the EIP-7702 additions.  Its
important subdirectories include:

```text
EvmYul/
|-- EVM/                  # EVM semantics, EIP-7702 model code, proofs, runners
|-- State/                # Accounts, transactions, blocks, substates, environments
|-- Maps/                 # Account, byte, and storage maps
|-- Yul/                  # Yul syntax, interpreter, state, and tests
|-- Data/                 # Shared data structures
|-- FFI/                  # Native FFI declarations and C support
|-- EllipticCurvesPy/     # Python cryptographic/precompile support
`-- SpongeHash/           # Hashing-related Lean support
```

Important model files include:

```text
EvmYul/EVM/Semantics.lean
EvmYul/EVM/State.lean
EvmYul/EVM/StateOps.lean
EvmYul/EVM/Gas.lean
EvmYul/State/Transaction.lean
EvmYul/State/TransactionOps.lean
```

### Correctness Property Files

The selected EIP-7702 correctness properties are organized into three theorem
families:

```text
EvmYul/EVM/CorrectnessProperty1/AuthorizationTupleSafety.lean
EvmYul/EVM/CorrectnessProperty2/DelegationPersistence.lean
EvmYul/EVM/CorrectnessProperty3/DelegationResolutionSafety.lean
```

Wrapper modules are provided at:

```text
EvmYul/EVM/CorrectnessProperty1.lean
EvmYul/EVM/CorrectnessProperty2.lean
EvmYul/EVM/CorrectnessProperty3.lean
```

The scope and verification status of these proof files is summarized in:

```text
correctness_properties_scope_and_verification_status.txt
```

## Correctness Properties

The proof files cover selected EIP-7702 behavior.

### Correctness Property 1: Authorization Tuple Safety

File:

```text
EvmYul/EVM/CorrectnessProperty1/AuthorizationTupleSafety.lean
```

This file proves selected properties of the authorization-list processing
transition.  The verified claims include valid nonzero authorization effects,
valid zero-address clearing behavior, invalid-tuple continuation,
accessed-authority updates, refund accumulation, authority nonce increments,
and last-valid-code selection.

### Correctness Property 2: Delegation Persistence

File:

```text
EvmYul/EVM/CorrectnessProperty2/DelegationPersistence.lean
```

This file proves a boundary-level persistence property.  If an
authorization-produced code update is already present in the post-authorization
state, then the modeled failed or reverted execution boundary selects a state
where that code update is still present.

This property is scoped to the failed/reverted execution boundary.  It does not
prove full transaction-final-state correctness or post-execution cleanup
preservation.

### Correctness Property 3: Delegation Resolution Safety

File:

```text
EvmYul/EVM/CorrectnessProperty3/DelegationResolutionSafety.lean
```

This file proves selected execution-time delegation-resolution properties.  The
verified claims include affected call-like entry points reaching the shared call
helper, effective-code selection through delegation targets, precompile
delegation selecting empty code, one-hop delegation resolution, selected
access-list updates, warm/cold delegated-target cost selection, and the modeled
sender-code exception for delegation-designation code.

Some CP3 claims are helper-path claims.  They should not be read as full
final-state theorems for arbitrary `call`, `Theta`, or transaction executions.

## Requirements

The project uses Lean 4 and Lake.  The Lean version is pinned in:

```text
lean-toolchain
```

The project also uses native FFI and Python-based cryptographic/precompile
support.  Depending on the target being built or tested, the following may be
needed:

- Git;
- Lean 4 and Lake;
- a C compiler/toolchain for native FFI objects;
- Python packages used by the precompile/test infrastructure.

## Setup

Clone the repository and initialize submodules:

```bash
git clone <repository-url>
cd formal-verification-of-ethereum-components
git submodule update --init --recursive
```

Build the Lean development:

```bash
lake build
```

On Windows, if Lake reports that an `.olean` file is locked, close running Lean
server/editor processes and rerun the command.

## Building and Checking Proof Files

Typecheck each correctness-property file directly:

```bash
lake env lean EvmYul/EVM/CorrectnessProperty1/AuthorizationTupleSafety.lean
lake env lean EvmYul/EVM/CorrectnessProperty2/DelegationPersistence.lean
lake env lean EvmYul/EVM/CorrectnessProperty3/DelegationResolutionSafety.lean
```

Build only the three correctness-property modules:

```bash
lake build \
  +EvmYul.EVM.CorrectnessProperty1.AuthorizationTupleSafety:olean \
  +EvmYul.EVM.CorrectnessProperty2.DelegationPersistence:olean \
  +EvmYul.EVM.CorrectnessProperty3.DelegationResolutionSafety:olean
```

PowerShell one-line form:

```powershell
lake build +EvmYul.EVM.CorrectnessProperty1.AuthorizationTupleSafety:olean +EvmYul.EVM.CorrectnessProperty2.DelegationPersistence:olean +EvmYul.EVM.CorrectnessProperty3.DelegationResolutionSafety:olean
```

Search the correctness-property files for proof holes or unsafe shortcuts:

```powershell
Select-String -Path EvmYul\EVM\CorrectnessProperty1\AuthorizationTupleSafety.lean,EvmYul\EVM\CorrectnessProperty2\DelegationPersistence.lean,EvmYul\EVM\CorrectnessProperty3\DelegationResolutionSafety.lean -Pattern "sorry|admit|axiom|unsafe|opaque|set_option"
```

## Testing

### General Test Commands

Run the general conformance test driver:

```bash
lake test -- <NUM_THREADS> 2> out_discard.txt
```

Run the Yul semantics tests:

```bash
lake exe yulSemanticsTests
```

### Prague EIP-7702 Complete Test Runner

Build the complete EIP-7702 fixture runner:

```bash
lake build complete_test_runner
```

Run it on the Prague EIP-7702 fixture corpus:

```bash
lake exe complete_test_runner PragueTests_EIP7702
```

The runner writes per-folder logs under `TestResults/`.  The recorded result
set included in this repository is stored separately as:

```text
TestResultsPrague/
```

Runner behavior and result interpretation are documented in:

```text
complete_test_runner_documentation.md
```

The recorded non-passing outcomes are summarized in:

```text
test_failures_summary.txt
```

## Recorded Test Result Scope

The recorded Prague EIP-7702 result set contains:

```text
3130 semantic passes
32 semantic failures
4 collection errors
0 skipped cases
```

The semantic failures are confined to Osaka-specific precompile fixtures.  The
collection errors are missing-fixture-file errors and are reported separately
from semantic execution failures.

The test results should be read as executable validation evidence, not as a
formal proof.  Transaction tests check transaction decoding/validation behavior;
state tests compare account-level post-state; blockchain tests exercise
block-level fixture validation.  See `complete_test_runner_documentation.md`
for the precise runner behavior.

## Verification Scope

The checked proof files establish selected properties of the Lean model under
their theorem assumptions.  They cover:

- selected authorization-list effects;
- selected failed/reverted execution-boundary persistence behavior;
- selected delegation-resolution and access-update behavior.

The repository does not claim:

- full Ethereum protocol correctness;
- full EVM bytecode execution correctness;
- full correctness of every EIP-7702 rule;
- correctness of any production client implementation;
- cryptographic correctness of hashing or signature recovery;
- full parser/RLP correctness;
- full gas-accounting correctness;
- full transaction-final-state correctness for all paths;
- complete security analysis of EIP-7702.

## Troubleshooting

### Submodule or fixture files are missing

Initialize submodules:

```bash
git submodule update --init --recursive
```

### Native FFI errors

If an executable reports that a native implementation such as `ffi.keccak256`
cannot be found, rebuild the relevant Lake target and ensure that a native C
toolchain is available.

### Existing test logs are being skipped

The complete test runner skips directories that already contain a result log.
For a fresh run, use a clean output folder or remove the old generated
`TestResults/` directory before rerunning.

## Contributing

When changing EIP-7702 model behavior, keep the theorem statements, proof
files, scope/status document, runner documentation, and recorded result summary
consistent.  At minimum, typecheck the affected correctness-property file and
rerun the relevant tests.

## License

See:

```text
license.txt
```
