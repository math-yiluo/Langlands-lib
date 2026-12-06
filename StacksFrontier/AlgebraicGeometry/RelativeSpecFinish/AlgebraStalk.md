# The pushout square for stalks of algebra pullback

Module `StacksFrontier.AlgebraicGeometry.RelativeSpecFinish.AlgebraStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The functor `stalkOnSheaf t` taking a sheaf of commutative rings to its stalk at a point preserves pushouts (`preservesColimitsOfShape_stalkOnSheaf`), being a left adjoint by the skyscraper-sheaf adjunction. Applying this to the pushout of sheaves that defines pullback of an algebra sheaf along a scheme morphism gives `isPushout_stalk_algebraPullback`. It expresses the resulting stalk as a pushout of the stalks of the inverse-image algebra and the new structure sheaf over the stalk of the inverse-image structure sheaf.

The module docstring also announces the identification of this pushout with a tensor product of stalks; that isomorphism is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpecFinish/AlgebraStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 3 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AffineAlgebraEquivalence.algebraInverseImageAlgebraStalk`, `Stacks.AffineAlgebraEquivalence.algebraStructureStalk`, `Stacks.AffineAlgebraEquivalence.inverseImageAlgebraStalk`, `Stacks.AffineAlgebraEquivalence.inverseImageBaseStalk`, `Stacks.AffineAlgebraEquivalence.stalkAlgebraPullbackIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
