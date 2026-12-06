# Degree-zero localization of a graded module at a homogeneous prime

Module `StacksFrontier.RingTheory.HomogeneousLocalization.DegreeZero.AtPrime`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a commutative ℕ-graded ring and M a compatibly ℤ-graded A-module. Let 𝔭 be a homogeneous prime, `f ∉ 𝔭` homogeneous of positive degree, and 𝔭′ a prime of `A_(f)` with the numerator test: a fraction of equal numerator and denominator degrees belongs to 𝔭′ exactly when its numerator belongs to 𝔭.

`HomogeneousLocalization.isLocalizedModule_atPrime` exhibits the degree-zero module at 𝔭 as the module localization of the degree-zero module at the powers of f by `A_(f) ∖ 𝔭′`. Both modules are defined as spans over `A_(f)` of fractions with homogeneous numerator and denominator of the same nonnegative degree, inside the full module localizations. The linear map is the restriction of the ordinary localization map along the inclusion of multiplicative sets.

`Stacks.GradedModule.DegreeZeroAtPrime.solution` verifies the localization criteria: denominators outside 𝔭′ act invertibly on the target, a power adjustment converts homogeneous denominators outside 𝔭 to chart denominators, and localization equalities are reduced to homogeneous relations using projection to the relevant graded piece. The result is stated with a supplied 𝔭′ satisfying the numerator test, not as a construction of the chart prime.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00JR](https://stacks.math.columbia.edu/tag/00JR) | `isLocalizedModule_atPrime` | The module equality `M_(𝔭) = (M_(f))_{𝔭'}`; the ring equality `S_(𝔭) = (S_(f))_{𝔭'}` is `AlgebraicGeometry.ProjectiveSpectrum.Proj.isLocalization_atPrime`. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 1.2.2 | `mk_mul_mk_eq_one` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/HomogeneousLocalization/DegreeZero/AtPrime.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
