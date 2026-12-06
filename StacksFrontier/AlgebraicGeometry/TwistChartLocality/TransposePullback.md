# Transposing a map along a composite adjunction

Module `StacksFrontier.AlgebraicGeometry.TwistChartLocality.TransposePullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`map_homEquiv_symm`: for adjunctions L₁ ⊣ R₁ and L₂ ⊣ R₂ and a map g : X → R₁Y, transpose g to L₁X → Y and apply L₂. The result is the transpose, along the composite adjunction L₁ ⋙ L₂ ⊣ R₂ ⋙ R₁, of g followed by R₁ applied to the unit Y → R₂L₂Y. The proof applies the composite hom-equivalence to both sides and simplifies with the unit and counit formulas for the transposes.

The module docstring also announces the application to the restriction of the twist comparison to an open; it is not in the file, which holds only this categorical identity.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistChartLocality/TransposePullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.TwistChartLocality.restrictFunctor_map_twistTranspose`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
