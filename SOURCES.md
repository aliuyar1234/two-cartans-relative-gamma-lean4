# Source provenance

The pinned [Lean toolchain](lean-toolchain) and [Mathlib manifest](lake-manifest.json) use Lean 4.37.0 and Mathlib v4.37.0, commit [b19a33db](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a).

## Brouwer's theorem

[FixedPointTheorems](FixedPointTheorems/) contains five files from [harfe/fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4/tree/93a3eed3364281a9dbf9652bb52356a8db65057c), adapted as needed for this toolchain. The [MIT license](FixedPointTheorems/LICENSE) and copyright notice are included. The proof uses the cubical Sperner argument and its consequence `brouwer_fixed_point` in [Cube.lean](Cartan/Cube.lean).

## Inductive limits

[GroupApproximation/Analysis](GroupApproximation/Analysis/) contains eight analytic infrastructure files selected from [SauersML/group-approximation](https://github.com/SauersML/group-approximation/tree/bbc5985f9c23d77f5d26396858a7683117af3655/GroupApproximation/Analysis), ported to this toolchain under the included [Apache-2.0 license](GroupApproximation/LICENSE). The completion module LIXLimitCompletion is trimmed to the generic completed limit and dense stages. The LIX prefixes are inherited names for the infrastructure. No answer to STW LIX is assumed.

The compact-cover argument in [Nuclear.lean](Cartan/Nuclear.lean) also draws on the approach in the [continuous-map nuclearity file](https://github.com/SauersML/group-approximation/blob/bbc5985f9c23d77f5d26396858a7683117af3655/GroupApproximation/Analysis/CStarContinuousMapNuclear.lean) of that project. Here the outgoing maps are defined directly on the inductive limit by compatible compressions along ordinary paths. The completely positive maps in the conclusion are Mathlib's bundled maps.

## Problem XLIX

[Audit.lean](Audit.lean) and [Cartan](Cartan/) contain the statement and construction for XLIX. The mathematical sources and definitions are linked in the [proof](../PROOF.md) and [priority search](../PRIORITY.md). All reused proofs are built from the included source or from the pinned dependencies.
