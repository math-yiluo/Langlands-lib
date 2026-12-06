# Open restriction and its adjunction on quasi-coherent derived categories

Module `StacksFrontier.AlgebraicGeometry.Duality.OpenImmersion.TwistedInverseImageRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let j : V → Y be an open immersion of schemes, with derived categories of V.Modules and Y.Modules given by arbitrary `HasDerivedCategory.{w}` instances. Given that the exact restriction `derivedRestrict j` preserves quasi-coherence of cohomology, `Stacks.Duality.OpenImmersion.quasiCoherentDerivedRestrict` is j^* : D_QCoh(𝒪_Y) ⥤ D_QCoh(𝒪_V), the full subcategories of objects with quasi-coherent cohomology; it is an abbreviation of `liftDerivedRestrict`. Given that Rj_* likewise preserves this property, `Stacks.Duality.OpenImmersion.quasiCoherentDerivedRestrictAdjunction` is the adjunction j^* ⊣ Rj_* between them, an abbreviation of `liftDerivedRestrictPushforwardAdjunction`.

The two preservation claims are hypotheses here. The comparison for twisted inverse image in Tag 0A9L discussed in the module docstring is not constructed in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/OpenImmersion/TwistedInverseImageRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Duality.OpenImmersion.twistedInverseImageRestrictionMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
