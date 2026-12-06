# Dualizing complexes are invariant under isomorphism

Module `StacksFrontier.AlgebraicGeometry.Duality.CohenMacaulaySchemeOfDualizingModule`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian commutative ring A and any model of D(A), `Stacks.Duality.ringIsDualizingComplex_of_iso` transports the dualizing-complex property along an isomorphism K ≅ L. A bounded injective model for the original object is also a model for the isomorphic object. Finiteness of the cohomology modules passes through the induced cohomology isomorphisms, and the homothety condition can be applied using the same injective representative. The module docstring announces [Stacks, Tag 0AWU], that a locally Noetherian scheme with an 𝒪_X-module ω_X such that ω_X[0] is dualizing is Cohen–Macaulay, and its affine step; none of these results is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/CohenMacaulaySchemeOfDualizingModule.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Duality.isCohenMacaulayRing_sections_of_hasDualizingModelOn`, `Stacks.Duality.isCohenMacaulay_of_exists_coherent_dualizingModule`, `Stacks.Duality.isCohenMacaulay_of_isDualizingComplex_single`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
