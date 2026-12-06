# The sheaf associated to a graded module on Proj

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjStructureSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S` be an ℕ-graded commutative ring with pieces `𝒜 d` and `M` a ℤ-graded `S`-module with pieces `𝒨 i`, compatible with the grading of `S` through a file-local instance `VAdd ℕ ℤ`. `ModuleFiber` is the localization of `M` at the complement of the point's underlying prime ideal: the full localization, not its degree-zero part. `IsModuleFraction` requires a family of fibre elements to admit a single homogeneous fraction `m / s` on its open, with numerator and denominator of the same degree. `locallyModuleFraction` imposes this on a neighbourhood of every point. Evaluating structure-sheaf sections in the fibres defines the scalar action; the local predicate gives the sheaf condition for `associatedModuleSheaf`, a `SheafOfModules` over Mathlib's structure sheaf in universe `max u v`, not an object of `Scheme.Modules`. `associatedModuleSheafSectionsEquiv` identifies its sections with these locally fractional families, and `associatedModuleSheaf_restrict_apply` makes restriction precomposition with the inclusion.

`degreeZeroToSection` maps `M₍f₎` to sections on `D₊(f)`, linearly over `S₍f₎`, by sending a fraction to itself in each fibre; `degreeZeroToSection_fraction` gives its value on `m / fⁿ`, and `moduleSections_locally_degreeZeroToSection` shows that every section is locally such an image, with `f` of positive degree. For `f ∈ 𝒜 d` with `d > 0`, `degreeZeroToSection_injective` detects zero by localization at maximal ideals of the degree-zero ring, through `D₊(f) ≅ Spec S₍f₎`. `degreeZeroToSection_surjective` uses a finite standard-open refinement of local fractional representatives and exact gluing of principal localizations over a cover whose defining elements generate the unit ideal. `associatedModuleSheafStandardOpenEquiv` is the resulting `S₍f₎`-linear isomorphism, oriented from sections to `M₍f₎`. `degreeZeroToSection_restriction` compares restriction with the algebraic degree-zero module map for inclusions of positive-degree homogeneous standard opens. Quasi-coherence of the sheaf is not stated.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01M6](https://stacks.math.columbia.edu/tag/01M6) | `associatedModuleSheaf` | part (3), the sheaf associated to a graded module |
| [01M6](https://stacks.math.columbia.edu/tag/01M6) | `degreeZeroToSection_injective` | part (3), injectivity of the standard-open comparison |
| [01M6](https://stacks.math.columbia.edu/tag/01M6) | `degreeZeroToSection_surjective` | part (3), surjectivity of the standard-open comparison |
| [01M6](https://stacks.math.columbia.edu/tag/01M6) | `associatedModuleSheafStandardOpenEquiv` | part (3), canonical linear identification on standard opens |
| [01M6](https://stacks.math.columbia.edu/tag/01M6) | `AlgebraicGeometry.ProjectiveSpectrum.Proj.structureSheaf` | part (1), the structure sheaf |
| [01M6](https://stacks.math.columbia.edu/tag/01M6) | `AlgebraicGeometry.Proj.toLocallyRingedSpace` | part (2), the homogeneous spectrum as a locally ringed space |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 VI 2.3.2 | `associatedModuleSheaf` | affine base |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjStructureSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 37 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ProjectiveSpectrum.Proj.associatedModuleSheafSectionModule`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
