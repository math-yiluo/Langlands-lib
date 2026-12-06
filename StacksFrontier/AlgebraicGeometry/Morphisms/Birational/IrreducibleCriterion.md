# Birationality from a generic stalk isomorphism and surjectivity

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IrreducibleCriterion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`genericPoint_eq_of_surjective`: a surjective morphism f : X ⟶ Y of irreducible schemes sends the generic point of X to that of Y, since the closure of f(η_X) contains f(X) = Y.

`isBirational_of_isIso_stalkMap_genericPoint`: if moreover the stalk map of f at the generic point of X is an isomorphism, then f is birational. Each scheme has exactly one generic point, so birationality reduces to these two facts. The schemes are not assumed reduced.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Birational/IrreducibleCriterion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
