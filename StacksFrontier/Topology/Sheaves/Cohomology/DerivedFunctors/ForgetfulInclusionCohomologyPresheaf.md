# Right derived functors followed by an exact functor

Module `StacksFrontier.Topology.Sheaves.Cohomology.DerivedFunctors.ForgetfulInclusionCohomologyPresheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A, B, C be abelian categories, A with injective resolutions, F : A ⥤ B an additive functor and G : B ⥤ C an additive functor that preserves homology.

## Main result

- `rightDerivedCompIso F G p`: for p ∈ ℕ, a natural isomorphism RᵖF ⋙ G ≅ Rᵖ(F ⋙ G), where F ⋙ G is also required to be additive.

Both sides are computed from the same chosen injective resolution, and G commutes with taking homology (`ShortComplex.mapHomologyIso`). Naturality is checked on a chain map representing the induced map of resolutions in the homotopy category.

## Watch for

F is not required to be left exact, although the docstring speaks of a left exact F. The module docstring announces that Rᵖ of the inclusion of sheaves of O-modules into presheaves, evaluated at an open U, is Hᵖ(U, −) (Tag 01ER); the file does not prove this. The tags table records the left exactness of that inclusion, a Mathlib instance that the file names.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01ER](https://stacks.math.columbia.edu/tag/01ER) | `SheafOfModules.Finite.forgetPreservesFiniteLimits` | left exact |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/DerivedFunctors/ForgetfulInclusionCohomologyPresheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedForget.evaluation_additive`, `Stacks.Cohomology.DerivedForget.rightDerivedForgetCohomologyIso`, `Stacks.Cohomology.DerivedForget.rightDerivedForgetCohomologyIso_naturality_open`, `Stacks.Cohomology.DerivedForget.rightDerivedForgetEvaluationIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
