# Reproducing the 01 archive's historical Lean proofs

This audit operates on the distributed `Lean/formal` source tree. It checks the formal statements in that tree. Consult the theorem-to-paper inventory for their mathematical scope, including the query budget, input class and order of quantifiers. Checking this tree alone does not certify extensions that only have paper proofs.

## Prepare the external dependencies

Use Python 3.11 or newer, Git and the Lean 4.33.1 distribution at commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. From a working copy of `Lean/formal/project`, run `lake exe cache get` with its distributed toolchain and manifest. The required mathlib commit is `0df444a360eaa60ab8c11dca51a86af692955474`. You may instead point the commands below at an existing matching cache. The nine third-party packages and the Lean distribution are shared prerequisites. Their sources and compiled libraries are outside the per-paper rebuild.

## Rebuild all local modules

Replace the three quoted input paths with your paths. Choose a build output directory that does not already exist.

```text
python -B rebuild.py --formal "/path/to/Lean/formal" --packages "/path/to/.lake/packages" --bin "/path/to/lean-4.33.1/bin" --out "./fresh-lean" --jobs 4
```

The script checks each project's Lake roots and git pins, checks the nine third-party checkouts for tracked changes, and rejects conflicting sources with the same Lean module name. It compiles each distinct local module directly with Lean, in dependency order and with warnings treated as errors. The local search path starts at an empty object directory. All copied legacy projects and the separate six-task one-percent bridge contribute to the list of inputs. Sources with the same module name and the same bytes compile only once. The result is an `inventory.json` mapping each source to all of its original paths and a `rebuild.json` with the generated object hashes.

The verification uses the imported library cache as a trusted dependency. New manuscript modules have separate build commands and a separate formalization inventory.

## Replay the generated objects in the kernel

After the strict build, use a new output directory for the per-group replay logs. The same command can also run alongside the build, as it accepts only modules with completed compilation receipts.

```text
python -B replay_modules.py --build "./fresh-lean" --packages "/path/to/.lake/packages" --bin "/path/to/lean-4.33.1/bin" --out "./replay-output" --jobs 1
python -B summarize_prints.py "./fresh-lean" "./compiler-axioms.json"
python -B check_evidence.py --formal "/path/to/Lean/formal"
```

The first command calls Lean's kernel checker `replayFromImports` for each named local module, checks the expected messages, and checks the built object against its hash before and after replay. A module count includes definitions, algorithms, proofs and the shipped audit drivers. It is distinct from a theorem count. The second command collects distinct declarations for which the shipped source requests an axiom print. The last command checks the source correspondence of the distributed receipts without running Lean.

The default checker replays each module over its own historical imports. This matters because different modules can independently generate helper theorems with the same Lean name. In addition, `official_check.py` runs the release's `leanchecker` executable on four central inputs. Its log files are in `evidence/official-cross-check`. Four checks from another run appear in `evidence/official`. The two runs cover six distinct inputs.

```text
python -B official_check.py --build "./fresh-lean" --packages "/path/to/.lake/packages" --bin "/path/to/lean-4.33.1/bin" --out "./official"
python -B declaration_audit.py --build "./fresh-lean" --packages "/path/to/.lake/packages" --bin "/path/to/lean-4.33.1/bin" --out "./all-axioms"
python -B frontier_axioms.py --build "./fresh-lean" --packages "/path/to/.lake/packages" --bin "/path/to/lean-4.33.1/bin" --out "./raw-frontier"
python -B verify_first_read.py --build "./fresh-lean" --packages "/path/to/.lake/packages" --bin "/path/to/lean-4.33.1/bin" --out "./first-read"
```

The axiom audit enumerates 10,891 local declaration occurrences and asks Lean for the transitive axiom sets of their names. The direct dependency check also inspects the stored types and bodies of all 10,891 occurrences, including separately generated proofs sharing a name. It rejects any local axiom and checks that each of the 3,658 external constants referenced by those local declarations uses only the three reported standard axioms. Lean's kernel-replay routine skips unsafe and partial implementation constants. The direct audit counted 78 such occurrences.

The final command separately verifies the new first-read normalization theorem. For any tape-dependent history-only rule, the compiled rule returns the same answer on every tape and every board and pays for each distinct cell in the original transcript exactly once. This gives equality of expected cost and success events, and an implication into the historical `WholeWindow.HasAlgorithm` interface for both input classes and all three tasks.

On Windows, `--min-free-gib` can limit admission of compiler or kernel-checker groups when the smaller of physical-memory and system-commit headroom is low. Use fewer jobs on resource-constrained machines. If a run stops, the respective `--resume` flag continues in that run's original directory and validates completed object hashes.

## 中文说明

从交付包中的 11 个 Lake 工程及百分之一精度的独立桥接文件收集源码，逐个比对模块名称、内容和锁定依赖，再从空的本地对象目录严格编译。相同源码的多个副本在清单中逐一列明，编译计数按去重后的模块计算。旧工程、当前新增证明以及仍依赖书面论证的结论，应分别查阅对应的定理与核验记录。
