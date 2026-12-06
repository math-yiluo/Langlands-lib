# A closed immersion as a quotient of ringed spaces

Module `StacksFrontier.AlgebraicGeometry.Duality.ClosedImmersionRightAdjointSheafHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion i : Z → W of schemes, `Stacks.Duality.closedQuotient` regards i as a `ClosedQuotientMorphismOfRingedSpaces` via `Stacks.ClosedImmersion.closedQuotientOfClosedImmersion`. This is an abbreviation independent of the choice of model of the derived category.

The module docstring announces [Stacks, Tag 0A9X], that for a pseudo-coherent closed immersion a right adjoint of Ri_* is R𝓗om(𝒪_Z, −) on bounded-below complexes; that result is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/ClosedImmersionRightAdjointSheafHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 1 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.Duality.bijective_comp_rightAdjointToDerivedSheafHom_app`, `Stacks.Duality.closedImmersionPushforwardModelIso`, `Stacks.Duality.hom_comp_rightAdjointToDerivedSheafHom_app`, `Stacks.Duality.isDerivedSheafHomRightAdjoint_of_pseudoCoherent`, `Stacks.Duality.rightAdjointToDerivedSheafHom`, `Stacks.Duality.rightAdjointToDerivedSheafHom_app`, `Stacks.Duality.tag0A9X`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
