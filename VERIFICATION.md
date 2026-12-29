# Verification of Problem XLIX

[Paper](PAPER.pdf) · [Proof commit `0474988e1aa634ff617f35dc4ad9c1236f5aba42`](https://github.com/aliuyar1234/two-cartans-relative-gamma-lean4/commit/0474988e1aa634ff617f35dc4ad9c1236f5aba42) · [DOI 10.5281/zenodo.25747209](https://doi.org/10.5281/zenodo.25747209)

## Source inventory

| Lean sources | Files | Lines |
| --- | ---: | ---: |
| Original proof in [Cartan/](Cartan/), [Cartan.lean](Cartan.lean) and [Audit.lean](Audit.lean) | 41 | 3,730 |
| Adapted [FixedPointTheorems](FixedPointTheorems/) modules for Brouwer’s theorem (MIT) | 5 | 2,972 |
| Adapted [GroupApproximation](GroupApproximation/) modules for inductive limits (Apache-2.0) | 8 | 1,979 |
| Separate [type checker](CheckType.lean) | 1 | 17 |
| Total | 55 | 8,698 |

Line counts use `wc -l`. [SOURCES.md](SOURCES.md) records upstream revisions and adaptations. The manifest also covers the three pinned configuration files. The release script and preprint accompany these inputs in the subsequent commit.

## Independent clean-room audits

The first audit ran on Linux x86-64 on `bx_nvnwacbe`. The table records that run. The publication check verifies the input hashes separately from the Lean runs.

| Check | Recorded result |
| --- | --- |
| Lean | 4.37.0 release, `x86_64-unknown-linux-gnu`, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` |
| Mathlib | v4.37.0, commit `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` in [lake-manifest.json](lake-manifest.json) |
| Source scan | 55 Lean files including the separate checker, 0 forbidden token matches |
| Clean build | `lake build` with `autoImplicit = false` and `warningAsError = true` in [lakefile.toml](lakefile.toml), 7,928 jobs, exit 0 |
| Public vocabulary | [CheckType.lean](CheckType.lean) passed, 138 direct constants in the type of `stw_problem_XLIX`, 23 from Init and 115 from Mathlib, 0 from elsewhere |
| Axioms | `[propext, Classical.choice, Quot.sound]` only |
| Fresh kernel replay | `lake env leanchecker --fresh --verbose Audit` passed, exit 0 |
| Final audit process | `CLEANROOM AUDIT 466 PASS`, exit 0 |

A second independent clean-room verification ran on 29 December 2026 on Linux x86-64 machine `bx_qqtgr7b2`, repeating the clean 7,928-job `lake build`, strict `Audit.lean` and `CheckType.lean` checks (138 direct constants from `Init` and `Mathlib` only, 0 outside), the axiom report `[propext, Classical.choice, Quot.sound]`, and `lake env leanchecker --fresh --verbose Audit` (exit 0 in 11 min 32.406 s).

The original run log, `orchestrator-cleanroom-audit.log`, has SHA-256 `13cbddad6b63e538a39ec649ef0edd11332f42d81441f39d5b63a0a2bd764f6a`. The table combines its output with the checked-in dependency pins and the source inventory. The original source scan checked the whole words `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` and `csimp`. Job counts depend on Lake and cache state.

## Reading the result

[Audit.lean](Audit.lean#L20) expands the predicates in the public theorem type. It supplies a nontrivial unital C*-algebra, its order, separability, simplicity for closed two-sided ideals, completely positive contractive finite-dimensional approximations, and a tracial state. Both unital star subalgebras are closed, equal to their commutants, regular, and equipped with faithful completely positive contractive bimodule projections.

The same pair works for every ultrafilter containing the tails. For bounded representatives in the indicated subalgebra, `null₂` means that the tracial square goes to zero uniformly over all tracial states. It encodes the partition, adjoint, idempotence and commutator relations in the uniform tracial ultrapower. The final limit quantifies over every sequence of traces, with tests either in the subalgebra or in the whole algebra.

| Paper | Formal proof in namespace `XLIX` |
| --- | --- |
| §2, Weyl representation and maps | [Bell](Cartan/Bell.lean), [Reveal](Cartan/Reveal.lean), [Step](Cartan/Step.lean), [BuildLevels](Cartan/BuildLevels.lean) |
| §3, ambient algebra | [ambient_simple](Cartan/Assembly.lean), [limit_trace](Cartan/Traces.lean), [ambient_nuclear](Cartan/Nuclear.lean), [ambient_trace](Cartan/UltraGood.lean) |
| §§4–5, Cartan properties | [bad_detect and good_detect](Cartan/Assembly.lean), [bad_renault and good_renault](Cartan/Conditional.lean) |
| §5, equal copies | [next_split](Cartan/Copies.lean), [good_ultra](Cartan/UltraGood.lean) |
| §6, fixed point estimate | [Cube](Cartan/Cube.lean), [BadEstimate](Cartan/BadEstimate.lean), [ScalarTest](Cartan/ScalarTest.lean), [StageTest](Cartan/StageTest.lean) |
| §6, one-element obstruction | [test_limit](Cartan/LimitTest.lean), [bad_no_half and bad_ultra](Cartan/Ultra.lean) |

The origin check concerns the public **type**. The proof uses local definitions, the two libraries credited in [SOURCES.md](SOURCES.md), and pinned dependencies. The theorem explicitly asserts distinctness and the four relative Γ conclusions. The stronger obstruction occurs in the proof. Nonconjugacy follows in the paper. Kernel replay checks formal terms. It cannot certify the translation of the question, the prose proof, or priority.

AI coding agents operated by the author assisted with mathematical development, Lean formalization, computation, testing and exposition. Adapted Lean modules from FixedPointTheorems (MIT) and GroupApproximation (Apache-2.0) retain their upstream licenses and notices. Independent human peer review is pending.

## Replay

Run [replay.sh](replay.sh) from a fresh checkout. With Git and Elan available, `lake exe cache get` can first fetch Mathlib's cache. The script verifies the manifest below and runs

```sh
lake env lean --version
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
lake env lean -DautoImplicit=false -DwarningAsError=true CheckType.lean
lake env leanchecker --fresh --verbose Audit
```

The default target builds the 54 local modules reachable from `Audit`. The separate checker imports that target. The last step replays its imported environment and `Audit` in a fresh kernel.

## SHA-256 manifest

The 58 lines below cover 55 Lean files and three pinned configuration files. They match the original local and remote input inventories. The source notes and two third-party license files were separately compared byte for byte. The manifest digest, including the final LF and excluding the Markdown delimiters, is

```text
901e81547d5604ed9ed340cbf14542062c79ef88a9aec529de7862c8eda73fda
```

To regenerate the manifest and verify the digest from the repository root, run

```sh
python3 - <<'PY'
from pathlib import Path
from hashlib import sha256
files = [p for p in Path('.').rglob('*.lean') if '.lake' not in p.parts]
files.extend(map(Path, ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']))
data = ''.join(f'{sha256(p.read_bytes()).hexdigest()}  {p.as_posix()}\n'
               for p in sorted(files)).encode('utf-8')
print(data.decode(), end='')
print('Manifest SHA-256', sha256(data).hexdigest())
assert len(files) == 58
assert sha256(data).hexdigest() == '901e81547d5604ed9ed340cbf14542062c79ef88a9aec529de7862c8eda73fda'
PY
```

<!-- BEGIN SHA256 -->
```text
4c166df7399683f33e56befe87939a40a8f1abf13205065cc1cbc43cdecb3e91  Audit.lean
d65918aa6e4831c0d24f52b5d6edd275f5e55e268716cb97f46bb5333998ad11  Cartan/Assembly.lean
236c69c8eee9c1dd65f9809dc3b6d23b7597338421b8f410a6bb7fa92454c064  Cartan/BadEstimate.lean
2b0347070d4a2bc49b643b768c34b695777c929654f99eda18c9cb015968a84b  Cartan/BadLimit.lean
63da2e2554f5297eb422922dbe8f57a507e98b2b2d223c0c59c13e4a280eb6e5  Cartan/BadNormal.lean
2ae8a2b8e0d401b7566fc0c54dcdbaf69ec28769c78fb71eb77b6f1c5bd5d256  Cartan/BadStep.lean
6e4e6f81a9af7cee4134b02b618dcd6b3f070b72b09eb49bdcff2da57c02dc0a  Cartan/Bell.lean
e61dd8b4239f02f8c0ec2e7c988833b8be0aac4d70104c51084e8d199034931c  Cartan/Block.lean
3da07716c2ff73989c05225214996fa533a314fa560cb51b379b2914ee64c73d  Cartan/BuildLevels.lean
c22748d8939d8d29a6a311e7f66d2f69f95f63b8932c372f5daec3378236054e  Cartan/CP.lean
6823ad1ee90bcda5f0308edcb3d82048fd48e22ff7d1b5d861dbd4d6301fc644  Cartan/CartanLimit.lean
99911e85c28a5d86f367adf1f0ce1d4b3e63b1113c83a5c413fd7ae80f99a446  Cartan/Chain.lean
7615355c0c4efa99ff83ed17e604a73fa2662115a06cad09d35faa930dac18c9  Cartan/Change.lean
b1c902de4605638b0b8f4bba4af25c4b679190a6774e482ec057d7c5bbc644b7  Cartan/Compress.lean
28e547f38ae5927f734198e99c76c8c57a0455f751a986334474683680500ee0  Cartan/Conditional.lean
43c58f197c7203061231b0aa469f60f2ed3f8d4a94071b9bfc93f47f8f02d9bb  Cartan/Copies.lean
c207775544576d45a7ac6b02a89e89a97681b15e71db8ed5ab979ea24623d49b  Cartan/Corners.lean
bc45c0b61641428f06eb3916e8053e04598e7ce6347521afc1707c67213c5ef5  Cartan/Cube.lean
eeb214bea0e5078200d29528f3dc808eb2fd6dc6957eb2e45a4bcb46265cef7e  Cartan/Definitions.lean
1423a864ddc09737be3d2af6349f004b61d70fe66adea52985def534c46500d6  Cartan/GoodLimit.lean
e36b048eaabee433b3107c45479752a248e4cb12048a34ec776d645b65f352bd  Cartan/GoodStep.lean
4f00b306051dc80a06bd054a498a8b36b53b0b092bfd42dbf8f9945b30f9092f  Cartan/Interpolation.lean
29d7ac10fd001cafaf2c52b6ba9af5f87fddc9087dda6b34170a2413428b869c  Cartan/Kraus.lean
0302b896e44e92ce47940f5864da1408ea30122d3b09a7190fcb42e571538786  Cartan/Levels.lean
e0ab88c6552e2274eae0f946969e954c289f7ad4ae8966a8143beea6559b14b6  Cartan/Limit.lean
f2a91e1402e03326177d9c0f1c09d7db83c2f808048fe878f0812acf5255e111  Cartan/LimitTest.lean
ba3adfc5f536b33cf3c64f7584da7e4b7ef5266da7e96a2a969582fa2f56a5d1  Cartan/Monomial.lean
bc3e2ac7ec788cf42268770a628f5d7b57738d41299becaa4ef0c3a81f9eec65  Cartan/Nuclear.lean
7c4e79917c0534f6d467fd63b42dc09f8c800d5bdcb4d1e18f2041c7250da71d  Cartan/Pinch.lean
cb4dd4d75bca8794bf66b74d0e6eb51147a410f3096e63e4845e5aacfa9ed1f5  Cartan/Reveal.lean
1c986e4e4343a7313fd83e27a7bc217b8bb0b957f5c435cc84ab0a5faab56e01  Cartan/Sample.lean
307049addaec996d02a7462619f9dd55c84aa0212050b3b00165f500eba9175f  Cartan/SampleCP.lean
6e4a07ee5ac783d013f2f4301020d9be0c753a0db357c1a75eb7aaab46b16b7d  Cartan/ScalarTest.lean
64b4dd268ece2df9a002bc9a593fab6ecbc48c6caf98b07ae21eeb34e037a11b  Cartan/Sections.lean
e7fb0fb0d63184692d23ca977f20a0834d186044285beed8737a0c56c4805e78  Cartan/Span.lean
c88cebe982b6fe5e7d09fff6414e87cdabba996d3f189e8427abd06e994c2ebf  Cartan/StageTest.lean
d34377630d0d3b9e580dbfe5ab95156af8ad01ecc4d5a918dd8783d722506649  Cartan/Step.lean
e93b1b40b750d301429e6ca3d83616e4c32a7c98fb5f72b607ca5d9f53fe1659  Cartan/Traces.lean
7d442a83dcd374d50680350153af6287f26c7f4a146f730193eef9166680fe2e  Cartan/Ultra.lean
1cee80d346a319d804cb582e7f392cb8d331af4d29890bc7aaa6cd2317865137  Cartan/UltraGood.lean
d4e89f97c891b2aba999bef378ad0f1e7a125a899904259ddf775308d57fe805  Cartan.lean
4f47450f84eece76a486a71ed5be0988272dcd6da9798612d5880d77413b24b9  CheckType.lean
25f1262c09c7d538193567f78201c015ca669bc0c0064a19d01e53f3f107586d  FixedPointTheorems/apply_cubical_sperner.lean
8959e8211fc8239f2a72b72ebdd2ae6741129f99dce310a7b5146143d67830c5  FixedPointTheorems/brouwer.lean
804c8c0d1687248bbb9e820e61d0e80aba7542ad15896bc846cb5fc702f3bc57  FixedPointTheorems/convex_homeos.lean
043ca4e0d2e0a560789276e3000666f9668cc255f3035609fc6499a91a0d4bf4  FixedPointTheorems/cubical_sperner.lean
f5b616d8b6c22c4785aada0de45dd1702ae923c511bfa24af05d6be4a0689fb3  FixedPointTheorems/cubical_sperner_prep.lean
d859b1c4c8b7dd1030fe92403f1603c74a83f8fa88d70c6b4bf00802656db034  GroupApproximation/Analysis/CStarCompletion.lean
0781c1c611142190dc7720a7e750ca53cb2fd3206e324ba824654ed936e1f60b  GroupApproximation/Analysis/CStarCompletionCoe.lean
c502ce0ed0b5247746804ec73b66d5a85c0f0d8e3a69b1a9f261c65ee3b97125  GroupApproximation/Analysis/CStarSimple.lean
74c8a36b823e5d182ff30d252d90f4d8166005e13a9308dc39bd4086925705df  GroupApproximation/Analysis/LIXLimitCompletion.lean
afa836599fb8507a8b29fcc8f54b426047e9ef14de36b58cee40ee9f42243c26  GroupApproximation/Analysis/LIXLimitSeparable.lean
0fc8f137dafc8b118f4a37f45bd43414647c49c2d23f9509a2461a1bd4471d00  GroupApproximation/Analysis/LIXLimitTower.lean
1ebb103d117afb3ef75db39e6917c2c0034e34883ca165d13da8d10e8211a993  GroupApproximation/Analysis/LIXSimplicity.lean
d2b0a0b8d61ce0872d65923e308937004b2436852858babfe5ee5c814ade8604  GroupApproximation/Analysis/LIXSimplicityInstance.lean
8c4ba9b2e5f07111fe2816f78e8a23216b74fb7434d06cf1dac828491b8268b4  lake-manifest.json
53f121e28c07924dec071c875472a87ec9415ff3ee3ff624f5d27f3bdc48dd1f  lakefile.toml
32041a819f6cae66777e74d0192fe085aca70cf6933c88130ce8a5a15166341e  lean-toolchain
```
<!-- END SHA256 -->
