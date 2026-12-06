# Derived Hom through a differential graded resolution

Module `StacksFrontier.RingTheory.Dualizing.DifferentialGradedResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R → A` be a map of commutative rings (all in one universe). `Dualizing.DGAResolution R A` (Situation 0BZB) bundles a differential graded `R`-algebra `E`, a homomorphism `toTarget` from `E` to `A` placed in degree zero, and the hypothesis `quasiIso` that it is bijective on cohomology in every degree.

- `DGAResolution.derivedEquivalence`: the equivalence `D(E, d) ≌ D(A)`, extension of scalars along the resolution followed by the identification of differential graded modules over `A` in degree zero with complexes of `A`-modules.
- `DGAResolution.restrictionTriangle`: its inverse followed by forgetting the `E`-action is isomorphic to restriction of scalars `D(A) ⥤ D(R)`; `forgetIso` is the same statement read from `D(E, d)`.
- `DGAResolution.derivedHomToResolution`: `R Hom(E, -) : D(R) ⥤ D(E, d)`, defined as `R Hom(A, -)` followed by the inverse equivalence; `derivedForget_adj_derivedHomToResolution` makes it right adjoint to the forgetful functor.
- `DGAResolution.derivedHom_comp_derivedEquivalence_iso` (Tag 0BZC): for any right adjoint `G` of the forgetful functor `D(E, d) ⥤ D(R)`, `R Hom(A, -) ≅ G ⋙ derivedEquivalence.functor`, by uniqueness of right adjoints.
- `derivedHomIsoGradedDualTensor` (Tag 0BZD): for any differential graded `R`-algebra `E`, with `resolvingBimodule E` (`E` as an `(E, R)`-bimodule) and `gradedDualBimodule E` (`N = Hom^•_R(E^•, R)`), if `E^•` is compact (`IsCompactBimodule`) and the internal hom computes derived Hom (`ComputesDerivedHom`), then derived Hom out of `E` is isomorphic to `- ⊗_R^𝐋 N`. It is the case `T = E` of `DifferentialGraded.Bimodule.derivedTensorHomDualFunctorIso`.

## Watch for

- The derived categories of `R`- and `A`-modules are taken at the standard model (`HasDerivedCategory.standard`).
- In Tag 0BZD, `D(R)` is the derived category of `R` as a differential graded algebra in degree zero (`baseAlgebra R`), and both compactness and the computation of derived Hom are hypotheses.
- The module docstring also announces derived extension of scalars `- ⊗_R^𝐋 E` with the second diagram of Situation 0BZB, and a closing section asserts that `hdual` fails for some resolution; neither construction nor witness is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BZB](https://stacks.math.columbia.edu/tag/0BZB) | `DGAResolution` | resolution data |
| [0BZB](https://stacks.math.columbia.edu/tag/0BZB) | `derivedEquivalence` | ordinary derived equivalence |
| [0BZB](https://stacks.math.columbia.edu/tag/0BZB) | `restrictionTriangle` | restriction triangle |
| [0BZC](https://stacks.math.columbia.edu/tag/0BZC) | `derivedHom_comp_derivedEquivalence_iso` |  |
| [0BZD](https://stacks.math.columbia.edu/tag/0BZD) | `derivedHomIsoGradedDualTensor` |  |
| [0BZB](https://stacks.math.columbia.edu/tag/0BZB) | `DifferentialGraded.Bimodule.derivedExtensionEquivalence` | horizontal equivalence |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DifferentialGradedResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 57 declarations of the source file 21 are kept. The 36 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
