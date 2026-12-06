# Fitting ideals and local factorization for étale algebras

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.FittingIdealEtale`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be a finite projective A-algebra (standing for finite locally free) and J an ideal of C. `fittingIdealZero_quotient_fg` (Tag 0812): if J is finitely generated, the zeroth Fitting ideal Fitt₀(C/J) over A is finitely generated. `map_fittingIdealZero_quotient_eq_mul_of_etale_away` (Tag 0812): if the localization C_h is étale over A, then the extension of Fitt₀(C/J) to C_h equals J·C_h times some ideal J' of C_h, which can be taken finitely generated when J is. The proof base changes to L = C_h, where the multiplication map L ⊗_A C → L is étale and surjective, hence the quotient by an idempotent; the resulting product decomposition splits Fitt₀ of the base-changed quotient as the image of J times the Fitting ideal of the complementary factor.

`exists_ideal_map_eq_mul_after_localization` (Tag 0813): let A → B be étale, a ∈ A, and J a finitely generated ideal of B with the image of a in √J. For every prime q of B there are a finitely generated ideal I of A with a ∈ √I, an element g ∉ q, and a finitely generated ideal J' of B_g with I·B_g = J·B_g · J'. No nonzerodivisor hypothesis on a is made. The proof writes B_g as a standard étale algebra, a localization of C = A[x]/(f) with f monic (so C is finite free over A), descends J·B_g to a finitely generated ideal K of C containing a power of a, and takes I = Fitt₀(C/K); since that power of a annihilates C/K, a lies in √I, and the factorization is the one of Tag 0812.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0812](https://stacks.math.columbia.edu/tag/0812) | `fittingIdealZero_quotient_fg` | finite generation of the Fitting ideal |
| [0812](https://stacks.math.columbia.edu/tag/0812) | `map_fittingIdealZero_quotient_eq_mul_of_etale_away` | factorization after localization |
| [0813](https://stacks.math.columbia.edu/tag/0813) | `exists_ideal_map_eq_mul_after_localization` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FittingIdealEtale.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
