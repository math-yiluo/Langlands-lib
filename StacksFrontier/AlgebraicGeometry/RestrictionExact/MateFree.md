# Commuting composites of left adjoints

Module `StacksFrontier.AlgebraicGeometry.RestrictionExact.MateFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose four adjunctions `Lᵢ ⊣ Rᵢ` are arranged in a square, with a natural isomorphism `R₁ ⋙ R₂ ≅ R₃ ⋙ R₄`. Then `Stacks.CategoryTheory.leftAdjointsCommOfRightAdjointsComm` gives a natural isomorphism `L₂ ⋙ L₁ ≅ L₄ ⋙ L₃`. Compose the adjunctions, transport one along the given right-adjoint isomorphism, and apply uniqueness of the left adjoint. This is a statement about composites on the same side of the adjunctions; it does not assert invertibility of a mixed Beck–Chevalley map.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RestrictionExact/MateFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
