# Irreducible specializations on a principal open

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.PolynomialIrreducibility`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A multivariate polynomial over a domain that is absolutely irreducible over the fraction field stays irreducible at every field-valued point of some nonempty principal open.

`MvPolynomial.exists_away_irreducible_map` takes a domain A, its fraction field K, an algebraically closed extension of K, a finite variable type, and a polynomial P over A. It assumes that the image of P in the polynomial ring over the algebraically closed extension is irreducible. It produces a nonzero element f of A such that for every field κ and every ring map from `Localization.Away f` to κ, the corresponding coefficient specialization of P is irreducible.

The proof bounds the support of possible factors using total degree. Coefficient equations express multiplication of two universal factors, and equations with auxiliary coefficients force each factor to have a nonzero coefficient of positive degree. These equations have no common zero over the algebraically closed extension. The Nullstellensatz and clearing denominators yield a nonzero constant in their ideal. The final open also inverts a nonzero coefficient of P in positive degree, ensuring the specialized polynomial is nonzero and a nonunit.

The test accepts any algebraically closed extension of K, including transcendental extensions. A, K, that extension, the variable type, and the specialization fields can live in separate Lean universes.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0557](https://stacks.math.columbia.edu/tag/0557) | `exists_away_irreducible_map` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 9.7.5 | `exists_away_irreducible_map` |  |
| EGA | IV 9.7.4 | `exists_away_irreducible_map` | c ⇒ b |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/PolynomialIrreducibility.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
