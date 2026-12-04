# Lean proofs for zero-sum matrix game query rounds

The manuscript's Appendix D and the [declaration index](proofs-delivery/evidence/registry.md) distinguish machine-checked results, mathematical proofs, and finite checks. The primary and supplementary distributions are kept side by side because several theorem statements refer to the same query model. Proofs that share mathematical content may also share modules.

## Checking the public files

Extract this complete ZIP in a short directory. From its root, use Python 3.11 or later:

```text
python -B proofs-delivery/verify.py integrity
python -B supplements/verify.py integrity
python -B supplements/verify.py plan --project HRadius --main proofs-delivery
```

The main archive includes the historical projects and eight extension groups. The supplements add H.1, I.14, E and J.6. The independent `rank-curve-source-and-replay.zip` covers J.3 and the small-rank regimes in J.6. The full I.14 two-term upper bound is in `supplements/EndpointUpper/Endpoint14-two-item-upper.zip`.

## Repeating a Lean check

Use Lean **4.33.1** (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), Git, and the nine dependency revisions pinned in `proofs-delivery/formal/project/lake-manifest.json`. The mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. Prepare the dependency sources and compiled mathlib libraries in a working copy of that Lake project (`lake exe cache get`). Substitute the directory of the Lean executables for `LEAN_BIN` and the populated `.lake/packages` directory for `LOCKED_PACKAGES`. Use fresh output directories outside the distribution. The recorded original runs used Windows; object hashes can depend on the platform and toolchain.

```text
python -B proofs-delivery/verify.py historical --bin LEAN_BIN --packages LOCKED_PACKAGES --work ../historical-recheck --jobs 2
python -B proofs-delivery/verify_extensions.py --project SingleLog --bin LEAN_BIN --packages LOCKED_PACKAGES --frozen-objects ../historical-recheck/build/objects --out ../single-log-recheck
python -B supplements/verify.py replay --project HRadius --main proofs-delivery --bin LEAN_BIN --packages LOCKED_PACKAGES --out ../radius-recheck
```

For the small-rank results, extract `rank-curve-source-and-replay.zip`, enter the extracted directory, and run `python -B verify_extensions.py --project RankCurveLean --bin LEAN_BIN --packages LOCKED_PACKAGES --out ../rank-recheck`. For the two-term upper bound, extract its ZIP separately and run `python -B package/verify_extensions.py --project EndpointLean --bin LEAN_BIN --packages LOCKED_PACKAGES --out ../two-term-recheck` from that root. The enclosed READMEs and recorded audits describe the declarations and hypotheses.

## Public edition

All Lean source files, toolchain locks and original kernel/axiom logs retain the bytes used in the archived review. Three historical examples now use user-supplied path arguments. The three source-root strings in `proofs-delivery/evidence/singlelog-original/plan.json` now refer to paths relative to `proofs-delivery/`. The public manifest for each tree and the supplement's cross-check of the main manifest have been regenerated. The original audit receipts still identify the original plan by its pre-publication hash. The mapping in `public-edition.json` distinguishes those identities. Public packaging and file-integrity checks do not rerun the historical Lean jobs.
