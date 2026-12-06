# Sections over an affine open

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.AffineSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an 𝒪_X-module F and an affine open V of X, `AlgebraicGeometry.moduleSpecSectionsIso` identifies global sections of the restriction of F along Spec Γ(X, V) ⟶ X with Γ(V, F), linearly over Γ(X, V). The map from the spectrum is assumed to carry an open immersion instance. The image of its whole source is V, so the equivalence for sections of a restriction gives the claimed isomorphism after identifying that image with V. Quasi-coherence of F is not required.

The module docstring also announces additive hom-set bijections, the identification of coextension-of-scalars sections with morphisms, and the computation of the right adjoint on affine opens; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BUZ](https://stacks.math.columbia.edu/tag/0BUZ) | `RingedSpaceModuleAdjunction.restrictScalarsHomAdjunction` | the adjunction |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/AffineSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.coextSecToHom`, `AlgebraicGeometry.sections_rightAdjoint_restrictionToStructureSheaf`, `CategoryTheory.ffAddEquiv`, `CategoryTheory.isoAddEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
