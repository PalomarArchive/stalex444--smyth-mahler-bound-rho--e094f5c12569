# Smyth’s Theorem in Lean — The Plastic Number ρ as a Sharp Lower Bound for Mahler Measure

Every nonreciprocal integer polynomial with nonzero constant term has Mahler measure at least ρ, and x³ − x − 1 attains that bound. The plastic number ρ is the real root of this cubic greater than one.

Our earlier Pisot Dimensional Theory (PDT) Palomar proved a lower bound for the field ℚ(ρ,Q) assuming Smyth’s inequality. Here we prove that inequality in Lean and use it to establish the field result unconditionally. The minimum Mahler measure among the field’s algebraic integers other than 0 and ±1 is exactly ρ.

## The four formal statements

Write M(P) for the multiplicative Mahler measure of an integer polynomial P and P* for the polynomial obtained by reversing its coefficients. Let Q be the real root of x⁴ − x − 1 greater than one.

1. If P(0) ≠ 0 and P* differs from both P and −P, then M(P) ≥ ρ, in every degree.
2. P(x) = x³ − x − 1 satisfies those conditions and M(P) = ρ.
3. In the degree-12 field K = ℚ(ρ,Q), the least Mahler measure among the algebraic integers other than 0, 1, and −1 is ρ. Each element is measured by its own minimal polynomial over the integers.
4. **Siegel’s theorem.** The plastic number ρ is the smallest Pisot number. It is a real algebraic integer greater than one, its other conjugates have modulus strictly less than one, and every Pisot number is at least ρ.

The first theorem formalizes C. J. Smyth’s 1971 bound. The proof builds power series from the roots and establishes the necessary coefficient inequalities by finite sums of squares. The second uses the previously verified cubic measure. For the third, `Smyth.Field.lower_bound_via_smyth` supplies the proof of the hypothesis in statement 18 of the earlier Hermite compositum entry. A second proof uses the field’s four possible generated subfields, the cubic and quartic minima, and the lower bound for integral generators of the full field. The element ρ attains the field minimum. Classifying every polynomial that attains the global minimum is a separate result.

For the fourth theorem, the Mahler measure of a Pisot number’s minimal polynomial equals the number itself. Smyth gives the bound when the polynomial is nonreciprocal. In the reciprocal case, each conjugate inside the unit circle has an inverse outside it. The Pisot number is the only root outside, so the minimal polynomial has degree at most two and the earlier degree bound applies. The proof also verifies that ρ belongs to the Pisot set. Siegel established the classical theorem in 1944, and Pierre Letouzey previously formalized it in Rocq. [Siegel’s paper](https://doi.org/10.1215/S0012-7094-44-01152-X) · [Letouzey’s Rocq proof](https://github.com/letouzey/hofstadter_g/blob/de2bc29a0b3a7dc1f57baf1131353856ee74ddf7/Siegel.v#L2834)

## Previous Palomar entries

| Entry | Contribution |
|---|---|
| [Mahler minima in degrees 2, 3, and 4](https://palomar-registry.org/entry?id=PALOMAR-2026-08-31-000004&version=1) | Cubic attainment and degree-specific lower bounds. |
| [The slowest settling clock on at most three letters](https://palomar-registry.org/entry?id=PALOMAR-2026-10-18-000019&version=1) | Its fourth registered statement bounds Pisot numbers of degree at most three. We use that bound and its proof that a Pisot number equals the Mahler measure of its minimal polynomial. |
| [Hermite’s signature theorem and the compositum](https://palomar-registry.org/entry?id=PALOMAR-2026-10-21-000012&version=1) | The subfield lattice, circle-freeness, and the earlier field bound conditional on Smyth’s inequality. |
| [Integral generators of least Mahler measure](https://palomar-registry.org/entry?id=PALOMAR-2026-11-17-000004&version=1) | The lower bound over elements generating the full field. Here the minimum is taken over all nontrivial algebraic integers, including those in proper subfields. |

The pinned solutions import the compatible degree-window modules from [arithmetic-of-time-slowest-clock](https://github.com/stalex444/arithmetic-of-time-slowest-clock/tree/49eafbab4af8899b2a66469697bf74683a88ce87) and the field modules from [pdt-integral-generator-heights](https://github.com/stalex444/pdt-integral-generator-heights/tree/c00797c899a74f6ecaaa1305112dd51bf1df0e40).

### Related clock registrations

The slowest-clock entry above supplies two lemmas for the proof of Siegel’s theorem. Three companion registrations describe the Padovan clock and its geometry.

| Clock registration | Connection to ρ |
|---|---|
| [The Arithmetic of Time, version 2](https://palomar-registry.org/entry?id=PALOMAR-2026-08-19-000006&version=2) | Proves chirality for the Padovan substitution and rules out long palindromes in its iterates. This is the companion to the slowest-clock classification. |
| [Sharp arithmetic separation in chiral Padovan histories](https://palomar-registry.org/entry?id=PALOMAR-2026-09-04-000004&version=1) | Gives quantitative return bounds for the Padovan clock and proves that substitution stages attain the separation bound. |
| [The least dimension of an inflation-symmetric model set](https://palomar-registry.org/entry?id=PALOMAR-2026-10-22-000030&version=1) | The ρ inflation on ℤ[ρ] has minimum physical-space dimension one in the cut-and-project setting. The joint ρQ inflation has minimum dimension five. |

### Other work on ρ and Q

- The earlier compositum entry computes the exact Mahler measure of the product ρQ and identifies its conjugates. [The compositum of the two Mahler minimizers, version 2](https://palomar-registry.org/entry?id=PALOMAR-2026-09-01-000005&version=2)
- The family-boundary entry places ρ at degree three in the sequence of positive roots of xⁿ − x − 1 for n ≥ 2. [The golden family’s boundary at n = 3](https://palomar-registry.org/entry?id=PALOMAR-2026-09-01-000012&version=1)
- The arithmetic classification isolates ρ and Q using three gauge-coupling windows within specified bounded polynomial families. Smyth’s theorem selects ρ by a different arithmetic condition that applies in every degree. [Three gauge-coupling windows](https://palomar-registry.org/entry?id=PALOMAR-2026-11-19-000013&version=1)

## Verification

On 19 November 2026, a local build at Lean v4.35.0-rc2 completed successfully.
Comparator matched all four statements, and both the Lean kernel and Nanoda
accepted the solution. The four proofs use only `propext`, `Classical.choice`,
and `Quot.sound`. The local replay ran on macOS without Linux sandbox isolation.

## Replay

In this standalone package, use the pinned toolchain and dependencies.

```sh
lake exe cache get
lake build SmythEntry.Challenge SmythEntry.Solution
lake env lake comparator --config=comparator.json
```

The Challenge imports Mathlib alone. Its four statement placeholders are intentional. Comparator checks the corresponding proved declarations in the Solution, using Lean and Nanoda. Sandboxed Comparator runs require a Linux environment with Bubblewrap. On the project checkout, `python3 palomar/smyth/stage.py /path/to/new-directory` exports this standalone layout from the canonical Lean sources. The exporter performs no network or registry operations.
