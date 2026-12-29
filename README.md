# Two Cartan subalgebras distinguished by relative uniform property Γ

**Ali Uyar** · Independent Researcher, Austria · 29 December 2026

[ORCID 0009-0005-7490-8446](https://orcid.org/0009-0005-7490-8446) · [aliuyar.dev](https://aliuyar.dev) · [ali@aliuyar.dev](mailto:ali@aliuyar.dev)

[Read the paper](PAPER.pdf) · [LaTeX source](PAPER.tex) · [Lean theorem](https://github.com/aliuyar1234/two-cartans-relative-gamma-lean4/blob/0474988e1aa634ff617f35dc4ad9c1236f5aba42/Audit.lean#L20-L68) · [Verification and hashes](VERIFICATION.md) · [DOI 10.5281/zenodo.25747209](https://doi.org/10.5281/zenodo.25747209)

## Schafhauser–Tikuisis–White Problem XLIX

Can a single unital simple separable nuclear C*-algebra contain Cartan subalgebras both with and without relative uniform property Γ? See [*Nuclear C*-algebras: 99 problems*, Problem XLIX, p. 48](https://arxiv.org/pdf/2506.10902v2#page=48).

**Yes.** We construct two Cartan subalgebras in the same norm inductive limit. The full diagonal distinguishes repeated copies of a matrix. Grouping the copies into equal parts gives projections that become central in norm and split traces uniformly on every element of the algebra.

The second Cartan acts by scalars on entire blocks of copies. A fixed point argument produces a single self-adjoint contraction whose trace no projection from this Cartan can halve simultaneously for all limit traces, even without centrality. Point evaluations in a Weyl basis ensure maximal abelianness. The same pair works for every free ultrafilter, so no automorphism carries one Cartan onto the other.

## Reproduce the checks

Use a fresh checkout of the [release repository](https://github.com/aliuyar1234/two-cartans-relative-gamma-lean4) with Git, Bash, Elan and either `sha256sum` or `shasum`. The first run needs network access for the pinned toolchain and dependencies unless available locally.

```sh
lake exe cache get
./replay.sh
```

The cache download is optional. The script verifies 58 inputs, builds the default target `Audit`, checks the public theorem and its vocabulary, and runs a fresh kernel replay. To regenerate the paper, run `tectonic -X compile PAPER.tex`.

## Proof and data availability

[Proof commit `0474988e1aa634ff617f35dc4ad9c1236f5aba42`](https://github.com/aliuyar1234/two-cartans-relative-gamma-lean4/commit/0474988e1aa634ff617f35dc4ad9c1236f5aba42) contains the formal result `stw_problem_XLIX` in [Audit.lean](Audit.lean#L20-L68). The release adds the paper, replay script and [verification record](VERIFICATION.md). The record maps the proof to the paper and explains the scope of the two clean-room audits.

The 41 original Lean files contain 3,730 lines. The release also includes five adapted modules for Brouwer’s theorem, eight for inductive limits and a separate type checker. [Original material](LICENSE) is MIT-licensed. [SOURCES.md](SOURCES.md) identifies the upstream revisions and links to the [MIT](FixedPointTheorems/LICENSE) and [Apache-2.0](GroupApproximation/LICENSE) licenses. Its two parent-directory links refer to working notes outside this distribution.

## Acknowledgement

AI coding agents operated by the author assisted with mathematical development, Lean formalization, computation, testing and exposition. Adapted Lean modules from FixedPointTheorems (MIT) and GroupApproximation (Apache-2.0) retain their upstream licenses and notices. Independent human peer review is pending.
