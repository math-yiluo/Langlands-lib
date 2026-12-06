# Regularity and global dimension of polynomial rings over fields

Module `StacksFrontier.RingTheory.MvPolynomial.RegularRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A polynomial algebra over a field in finitely many variables is regular, and both its global dimension and the Krull dimension at each maximal ideal equal the number of variables.

`Stacks.PolynomialRing.GlobalDimension.solution` and the restatement `MvPolynomial.isRegularRing_and_iSup_projectiveDimension_eq_and_isRegularLocalRing_localization` give all three conclusions for a field `k` and a finite index type `ι`. For each maximal ideal of `MvPolynomial ι k`, the local conclusion applies to any commutative algebra `A` equipped with the corresponding `IsLocalization.AtPrime` instance.

The proof renames the variables by `Fin (Nat.card ι)` and transports regularity and Krull dimension from the concrete maximal localization (Tag 00OP, in `StacksFrontier.RingTheory.MvPolynomial.MaximalIdeal`) along a ring equivalence. It then applies `isRegularRing_tfae` for Noetherian rings, using the common dimension at every maximal ideal to supply both the upper bound and a maximal ideal attaining it (Tag 00OE).

Global dimension is expressed as the supremum of `projectiveDimension` in `WithBot ℕ∞` over modules in the universe of the polynomial ring. The localization ring can live in its own universe.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00OQ](https://stacks.math.columbia.edu/tag/00OQ) | `isRegularRing_and_iSup_projectiveDimension_eq_and_isRegularLocalRing_localization` | The number of variables is `Nat.card ι` for an arbitrary finite index type `ι`, the global dimension is the supremum of the projective dimensions of all modules (Mathlib has no name for it), and the localization at a maximal ideal is an abstract `IsLocalization.AtPrime`. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 6.5.5 | `isRegularRing_and_iSup_projectiveDimension_eq_of_forall_isMaximal` | partial |
| SGA | 6 VI 1.5.2 | `isRegularRing_and_iSup_projectiveDimension_eq_and_isRegularLocalRing_localization` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/MvPolynomial/RegularRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
