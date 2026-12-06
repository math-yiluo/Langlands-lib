# Structure sheaf sections of projective space over affine opens

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.DegreeZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the structure morphism of projective n-space over any scheme S, `isIso_app_structureMorphism_projectiveSpaceOver` proves that the map from functions on an affine open of S to functions on its inverse image is an isomorphism.

The calculation for a coefficient spectrum (`isIso_appTop_structureMorphism_projectiveSpaceOverRing`) compares the model with the Proj of the polynomial ring, where the coefficient map to global sections is bijective; `polyDegreeZeroHom_eq` matches the two descriptions of the map to the degree-zero ring. The result passes to an affine scheme (`isIso_appTop_structureMorphism_projectiveSpaceOver`) by its identification with the spectrum of its global sections, and to an affine open in any base by the cartesian restriction square. The general steps are `isIso_appTop_of_sq` (transport along an isomorphism of morphisms) and `isIso_app_of_isIso_appTop_morphismRestrict` (from the restriction over an open of the target). This is an underived, degree-zero calculation for the structure sheaf. The module docstring also lists a bijectivity form of the statement over affine opens; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XW](https://stacks.math.columbia.edu/tag/01XW) | `isIso_app_structureMorphism_projectiveSpaceOver` | the degree-zero clause at the zeroth twist, sectionwise and for the underived direct image: the structure morphism of ℙⁿ_S induces an isomorphism Γ(S, V) ≅ Γ(ℙⁿ_S, f⁻¹V) for every affine open V of the base, which is f_* 𝒪 = 𝒪_S on a basis of opens. The degree-zero row at every twist, assembled as an isomorphism of module sheaves on S and in the R⁰ f_* spelling, is ProjectiveSpaceHigherDirectImage.baseDegreeSheafIsoPushforwardTwistOver and ...baseDegreeSheafIsoRightDerivedPushforwardTwistOver in ...DegreeZeroRow; the whole display, its three rows in one statement at n >= 1, is ...rightDerivedPlusPushforwardTwistOverDisplay in ...Display |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 7 XI 1.1 | `isIso_appTop_structureMorphism_projectiveSpaceOverRing` | 1.1(ii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/DegreeZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.bijective_app_structureMorphism_projectiveSpaceOver`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
