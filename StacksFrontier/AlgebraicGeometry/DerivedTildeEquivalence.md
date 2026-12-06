# The derived sheafification–sections adjunction and its unit

Module `StacksFrontier.AlgebraicGeometry.DerivedTildeEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, with any chosen models of D(R) and of the derived category of 𝒪_{Spec R}-modules, `derivedTildeGlobalSectionsAdjunction` makes derived sheafification on D(R), followed by inclusion into the derived category of all module sheaves on Spec R, left adjoint to derived global sections. The construction derives the ordinary adjunction through `Stacks.SmallDerivedCategory.derivedAdjunction`, using K-injective resolutions of complexes of 𝒪_{Spec R}-modules, and records a formula for the unit on a cochain complex: the termwise unit is followed by the comparison from termwise to derived global sections.

`isIso_derivedTildeGlobalSectionsAdjunction_unit_app` proves that the unit at an object of D(R) is invertible if that comparison is invertible for every termwise associated sheaf of a cochain complex of R-modules. Represent the object by a complex, use invertibility of the ordinary affine unit and the supplied comparison, then transport along the representing isomorphism. The invertibility of the comparison is a hypothesis, not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/DerivedTildeEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
