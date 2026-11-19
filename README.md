# Smyth’s Mahler bound and the plastic number

Let ρ be the real root greater than one of x³ − x − 1. For an integer polynomial P, write M(P) for its multiplicative Mahler measure and P* for the polynomial obtained by reversing its coefficients.

1. If P(0) ≠ 0 and P* differs from both P and −P, then M(P) ≥ ρ, in every degree.
2. P(x) = x³ − x − 1 satisfies those conditions and M(P) = ρ.
3. In the degree-12 field K obtained by adjoining roots of x³ − x − 1 and x⁴ − x − 1, the least Mahler measure among the algebraic integers other than 0, 1, and −1 is ρ. Each element is measured by its own minimal polynomial over the integers.

The first theorem formalizes C. J. Smyth’s 1971 bound. The proof builds power series from the roots and establishes the necessary coefficient inequalities by finite sums of squares. The second uses the previously verified cubic measure. The third has two proofs of its lower bound. One supplies Smyth’s theorem to the explicit hypothesis in the earlier field development. The other uses the field’s four possible generated subfields, the cubic and quartic minima, and the lower bound for integral generators of the full field. The element ρ attains the field minimum. Classifying every polynomial that attains the global minimum is a separate result.

## Previous Palomar entries

| Entry | Contribution |
|---|---|
| [Mahler minima in degrees 2, 3, and 4](https://palomar-registry.org/entry?id=PALOMAR-2026-08-31-000004&version=1) | Cubic attainment and degree-specific lower bounds. |
| [The slowest settling clock on at most three letters](https://palomar-registry.org/entry?id=PALOMAR-2026-10-18-000019&version=1) | Its registered source includes the compatible Lean modules used here for those degree-specific bounds. |
| [Hermite’s signature theorem and the compositum](https://palomar-registry.org/entry?id=PALOMAR-2026-10-21-000012&version=1) | The subfield lattice, circle-freeness, and the earlier field bound conditional on Smyth’s inequality. |
| [Integral generators of least Mahler measure](https://palomar-registry.org/entry?id=PALOMAR-2026-11-17-000004&version=1) | The lower bound over elements generating the full field. Here the minimum is taken over all nontrivial algebraic integers, including those in proper subfields. |

The pinned solutions import the compatible degree-window modules from [arithmetic-of-time-slowest-clock](https://github.com/stalex444/arithmetic-of-time-slowest-clock/tree/49eafbab4af8899b2a66469697bf74683a88ce87) and the field modules from [pdt-integral-generator-heights](https://github.com/stalex444/pdt-integral-generator-heights/tree/c00797c899a74f6ecaaa1305112dd51bf1df0e40).

Three related entries study the same constants from other directions.

- The earlier compositum entry computes the exact Mahler measure of the product ρQ and identifies its conjugates. [The compositum of the two Mahler minimizers, version 2](https://palomar-registry.org/entry?id=PALOMAR-2026-09-01-000005&version=2)
- The family-boundary entry places ρ at degree three in the sequence of positive roots of xⁿ − x − 1 for n ≥ 2. [The golden family’s boundary at n = 3](https://palomar-registry.org/entry?id=PALOMAR-2026-09-01-000012&version=1)
- The arithmetic classification isolates ρ and Q using three gauge-coupling windows within specified bounded polynomial families. Smyth’s theorem selects ρ by a different arithmetic condition that applies in every degree. [Three gauge-coupling windows](https://palomar-registry.org/entry?id=PALOMAR-2026-11-19-000013&version=1)

## Verification

On 19 November 2026, a local build at Lean v4.35.0-rc2 completed successfully.
Comparator matched all three statements, and both the Lean kernel and Nanoda
accepted the solution. The three proofs use only `propext`, `Classical.choice`,
and `Quot.sound`. The local replay ran on macOS without Linux sandbox isolation.

## Replay

In this standalone package, use the pinned toolchain and dependencies.

```sh
lake exe cache get
lake build SmythEntry.Challenge SmythEntry.Solution
lake comparator --config=comparator.json
```

The Challenge imports Mathlib alone. Its three statement placeholders are intentional. Comparator checks the corresponding proved declarations in the Solution, using Lean and Nanoda. Sandboxed Comparator runs require a Linux environment with Bubblewrap. On the project checkout, `python3 palomar/smyth/stage.py /path/to/new-directory` exports this standalone layout from the canonical Lean sources. The exporter performs no network or registry operations.
