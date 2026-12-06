# Reducing the finite-over-smooth chain to shrinking and generalization

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.FromGenericFibreIrreducibility`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The proposition `LocusStableUnderGeneralization` says that, for a flat morphism of finite presentation with geometrically reduced fibres and a section, the union of the fibrewise connected components meeting the section is stable under generalization. Given `GeometricallyIrreducibleAfterShrinking` (the conclusion of Tag 0559, taken as a hypothesis), the file proves the constructibility statement `Statement055P` (`statement055P_of_geometricallyIrreducibleAfterShrinking`). Adding stability under generalization yields openness, `Statement055R` (`statement055R_of_geometricallyIrreducibleAfterShrinking`).

These two statements feed the connected-component spread-out result 057I, then the geometrically connected and integral open results 055W and 057J, and finally the finite-over-smooth description with geometrically integral fibres, 057K. The theorems `statement057I_of_geometricallyIrreducibleAfterShrinking`, `statement055W_of_geometricallyIrreducibleAfterShrinking`, `statement057J_of_geometricallyIrreducibleAfterShrinking` and `statement057K_of_geometricallyIrreducibleAfterShrinking` package those implications under the same two explicit inputs; they do not prove the shrinking input or the generalization stability here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/FromGenericFibreIrreducibility.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
