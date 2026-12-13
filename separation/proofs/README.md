# Lean proofs · v2.0

[Theorem index](index.md) · [中文命题索引](index.zh-CN.md) · [Main paper](../paper-en.pdf) · [中文主文](../paper-zh.pdf) · [Reproduction guide](../README.md)

**To check a theorem**, open the index, select the page number for its paper statement and follow the Lean links for its formal type and axiom record. **To rerun the checks**, start with the two commands below the table. The Windows object archives are needed only for the rebuild.

**中文复核入口**　[对照表](index.zh-CN.md)覆盖主文 27 个编号命题，另列最大分离比、精度区间和附录 G 的应用。页码链接到双语源码，声明名称链接到日志。前两条 Python 命令只核对已有记录。重建时请从本目录运行下方完整命令，统一使用 `$prior` 与 `$add` 路径。旧版子目录保留了当时的说明。

## Scope of verification

Read Section 11 for the formal model. The confidence-ratio argument in Appendix G.3 and parts of G.4 remain paper proofs. The companion is outside the scope of the Lean index.

| Claim | What to inspect |
|---|---|
| Theorem 1 | [Main statement](baseline/src/M5TheoremOne.lean), [termination](baseline/src/M5Honest.lean), [same-run guarantee](notes/semantic-lean/PaperMain.lean). Cost counts distinct addresses in expectation. The two outputs must succeed on the same run. |
| Lemma 7 | [Public external rules](notes/semantic-lean/PaperExternalPublic.lean) and [prefix guarantees](notes/semantic-lean/PaperExternal.lean). The outside rule has its own state and sees the specified public history. The probability bound applies to each fixed rule. |
| Theorem 8 | [Direct query bound](lean/src/RatioTheorem8.lean) and [rational probabilities](lean-add13/src/Rational8.lean). Existence of a rational tape law gives no polynomial running-time bound. |
| Theorem 20 and Section 9.3 | [Printed20](lean-add13/src/Printed20.lean) uses the paper's parameter split. [RatioBand](lean-band/RatioBand.lean) shows that a whole interval attains the largest order of separation. The dimension threshold can depend on the fixed interval parameter. |
| Applications | [Bimatrix threshold](lean-add13/src/G2Threshold.lean) covers rational payoffs. [Observed actions](lean-add13/src/G4Result.lean) has matching bounds in polynomial-accuracy and high-confidence regimes. At constant confidence the sharp fixed-accuracy upper bound and the sharp critical-accuracy lower bound remain paper proofs. Appendix G.3's confidence-ratio corollary also remains a paper proof. |

## Check the records

Run these commands from this directory, or from the root of the extracted `proof-bundle.zip`. Python 3.12 is recommended.

```sh
python -X utf8 -B check_records.py
python -X utf8 -B lean-add13/verify.py
```

The scripts compare saved hashes, logs and declaration records. They do not run Lean. The three directories beginning with `lean` retain earlier release names, logs and documentation. Use [the current index](index.md) for page numbers. The older `lean-add13/verify_release.py` is specific to an archived desktop layout and is not part of this procedure.

## Rebuild the added proofs

Run the complete sequence from this directory. In the older `lean-band` notes, `$old` corresponds to `$prior` here and `$new` to `$add`.

Use Windows x64 and Lean 4.33.1 with Git and compiled Lake packages at the [recorded revisions](lean-add13/evidence/result.json). The external packages and Lean toolchain are separate dependencies. The two Windows archives on the [release page](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/tag/v2.0) contain the 826 historical objects and the 526 baseline objects. Check their SHA-256 sums before using them. Choose fresh short paths and adjust the first three variables. Run PowerShell from the directory containing this guide.

```powershell
$bin = 'E:\review\lean-4.33.1-windows\bin'
$packages = 'E:\review\project\.lake\packages'
$downloads = 'E:\review\downloads'
$objects = 'E:\review\objects'
$built = 'E:\review\built'
$prior = 'E:\review\prior'
$add = 'E:\review\add'
$band = 'E:\review\band'
python -X utf8 -B check_records.py --archives $downloads
if ($LASTEXITCODE -ne 0) { throw 'Object check failed' }
Expand-Archive -LiteralPath "$downloads\windows-4.33.1-objects.zip" -DestinationPath $objects
Expand-Archive -LiteralPath "$downloads\baseline526-lean4.33.1-win.zip" -DestinationPath $built
$common = @('--bin',$bin,'--packages',$packages,'--objects',$objects,'--base-build',$built)
$core = $common + @('--baseline','baseline','--jobs','2')
python -X utf8 -B lean/rebuild.py @core --work $prior
if ($LASTEXITCODE -ne 0) { throw 'Baseline extension failed' }
python -X utf8 -B lean/concrete.py @core --work $prior
if ($LASTEXITCODE -ne 0) { throw 'Specialization failed' }
python -X utf8 -B lean-add13/recheck.py @core --prior lean --prior-build $prior --work $add
if ($LASTEXITCODE -ne 0) { throw 'Addendum failed' }
python -X utf8 -B lean-band/recheck_band.py @common --prior-build $prior --add-build $add --work $band
if ($LASTEXITCODE -ne 0) { throw 'Interval theorem failed' }
```

This procedure checks the saved dependencies and rebuilds 52 modules, the concrete specialization, 29 further modules and the interval theorem. The historical replay is recorded in [AllReplay.log](notes/replay-v6/AllReplay.log) and [Supplements.json](notes/replay-v6/Supplements.json). To inspect the 826 historical dependencies use the [v1.1 proof bundle](https://github.com/hhaa0716/zero-sum-matrix-games-query-rounds/releases/download/v1.1/proof-bundle.zip) and its [binding](baseline/archive-audit/evidence/binding.json). For the optional 526-module rebuild, place that download at `baseline/proof-bundle-v1.1.zip` and see `python baseline/verify.py --help`. The [third-party fixed-point source record](baseline/Brouwer-source.json) identifies the upstream revision and MIT license. Copyright notices remain in the adapted files.
