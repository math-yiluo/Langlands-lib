# Flat locally finitely presented maps are perfect

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.Flat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X → S flat and locally of finite presentation, `AlgebraicGeometry.perfect_of_flat_of_locallyOfFinitePresentation` gives perfectness of f; it is an instance. On affine opens in source and target with one mapping into the other, the induced ring map is flat and finitely presented. The algebraic perfectness theorem (Tag 067J) then supplies the required condition for every certified derived tensor product. The module docstring also announces that a perfect morphism is pseudo-coherent and locally of finite presentation, and the equivalence of Tag 068A; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/Flat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.flat_and_perfect_iff_flat_and_locallyOfFinitePresentation`, `AlgebraicGeometry.locallyOfFinitePresentation_of_perfect`, `AlgebraicGeometry.pseudoCoherent_of_perfect`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
