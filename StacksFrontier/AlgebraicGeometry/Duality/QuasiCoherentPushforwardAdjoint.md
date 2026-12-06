# A conditional right adjoint to quasi-coherent derived direct image

Module `StacksFrontier.AlgebraicGeometry.Duality.QuasiCoherentPushforwardAdjoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Functorial K-injective resolutions give total right derived functors along the quasi-isomorphisms for every functor out of the homotopy category of a Grothendieck abelian category (`hasRightDerivedFunctor_of_isGrothendieckAbelian`). This constructs the unbounded derived direct image Rf_* for sheaves of modules on schemes (`derivedPushforward`), at any model of the derived categories. `quasiCoherentDerivedCategory` is the full subcategory D_QCoh of complexes whose cohomology sheaves are all quasi-coherent. Given the explicit hypothesis that Rf_* preserves quasi-coherent cohomology, `quasiCoherentDerivedPushforward` restricts it to these full subcategories.

The theorem `isLeftAdjoint_quasiCoherentDerivedPushforward` gives the restricted functor a right adjoint by Brown representability. It assumes both full subcategories are triangulated, the source has coproducts indexed by the morphism universe w of the derived categories and a family of compact objects whose shifts jointly detect zero, and the restricted direct image is triangulated, compatible with shift and preserves those coproducts. Thus the theorem proves the formal implication from these inputs, not the geometric hypotheses of Tag 0A9E for a scheme morphism.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 II 3.7 | `quasiCoherentDerivedCategory` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/QuasiCoherentPushforwardAdjoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
