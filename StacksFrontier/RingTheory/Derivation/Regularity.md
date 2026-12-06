# Regularity from derivations and J-2 criteria

Module `StacksFrontier.RingTheory.Derivation.Regularity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Derivations are ordinary derivations, written `Derivation ℤ R R`.

- `isRegularRing_quotient_span_singleton_of_isUnit_derivation`: if R is a regular ring, f ∈ R and D is a derivation with D f a unit in R/(f), then R/(f) is regular. At a prime of R/(f), localized, D f is a unit, so f is not in the square of the maximal ideal (a derivation sends m² into m), and the quotient of a regular local ring by such an element is regular local.
- `isRegularRing_quotient_polynomial_sub_C_of_isUnit_derivation`: if R is regular and D f is a unit in R, then R[X]/(p(X) − f) is regular for every p ∈ ℤ[X]. The derivation of R[X] acting on coefficients sends p(X) − f to −D f, and the first result applies.
- `exists_derivation_apply_ne_zero_of_not_pow_fractionRing`: let B be a domain of prime characteristic p, of finite type over a Noetherian local ring R that is adically complete for its maximal ideal, with fraction field K. If f ∈ B is not a p-th power in K, some derivation D of B has D f ≠ 0. The proof replaces R by its image in B and uses a finite injective map from a power series ring over a field together with a p-basis.
- `isJ0_of_isPrecomplete_maximalIdeal`: a Noetherian local domain that is precomplete for its maximal ideal is J-0 (`IsJ0`). By the Cohen structure theorem it is finite over a regular complete local ring; in characteristic zero the extension of fraction fields is separable, and in characteristic p one adjoins generators one at a time.
- `isJ2_of_standard_classes_and_finiteType`: a single conjunction stating that fields, Noetherian local rings precomplete for the maximal ideal, ℤ, Noetherian local rings with `ringKrullDim R = 1`, Nagata rings with `ringKrullDim R = 1`, and Dedekind domains of characteristic zero are J-2 (`StacksIsJ2`), and that a finite-type algebra over a J-2 ring is J-2.
- `isJ2_of_isNagataRing_of_krullDimLE_one`: the Nagata case under the weaker hypothesis `Ring.KrullDimLE 1 R`.
- `isJ1_of_ringEquiv`: J-1 (`StacksIsJ1`) is invariant under ring isomorphisms.

The J-2 cases go through the library's characterisations `isJ2_tfae` of J-2.

The module docstring also announces a criterion with a matrix of derivations for a finite family in a regular local ring (Tag 0GEE); that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07PF](https://stacks.math.columbia.edu/tag/07PF) | `isRegularRing_quotient_span_singleton_of_isUnit_derivation` |  |
| [07PG](https://stacks.math.columbia.edu/tag/07PG) | `isRegularRing_quotient_polynomial_sub_C_of_isUnit_derivation` |  |
| [07PH](https://stacks.math.columbia.edu/tag/07PH) | `exists_derivation_apply_ne_zero_of_not_pow_fractionRing` |  |
| [07PI](https://stacks.math.columbia.edu/tag/07PI) | `isJ0_of_isPrecomplete_maximalIdeal` |  |
| [07PJ](https://stacks.math.columbia.edu/tag/07PJ) | `isJ2_of_standard_classes_and_finiteType` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.12.6 | `isJ2_of_isDedekindDomain_of_charZero` | clause (i), affine case |
| EGA | IV 7.8.4 | `isJ2_of_isDedekindDomain_of_charZero` | partial |
| SGA | 5 I 3.1.1 | `isJ2_of_isDedekindDomain_of_charZero` | special case |
| EGA | 0 22.7.6 | `isJ2_of_standard_classes_and_finiteType` |  |
| EGA | IV 6.12.6 | `isJ2_of_standard_classes_and_finiteType` | (i) |
| SGA | 5 I 3.1.1 | `isJ2_of_standard_classes_and_finiteType` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Derivation/Regularity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 51 declarations of the source file 47 are kept. The 4 left out are not needed by the results for which the extract is made: `derivationCotangent`, `derivationCotangent_toCotangent`, `isRegularLocalRing_quotient_span_range_and_isRegular_of_isUnit_det_derivation`, `nontrivial_quotient_span_singleton`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
