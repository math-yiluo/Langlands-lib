# Fibre dimension along specialization

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.GenericFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X ⟶ S locally of finite type and η specializing to x in X, `AlgebraicGeometry.fiberDimensionAt_le_of_specializes` proves that the local dimension of the fibre through η at η is at most that of the fibre through x at x. For any natural n, the locus where that dimension is at most n is open, so every such bound at x holds also at its generalization η. This gives the inequality in the extended dimension order. The two points need not be in the same fibre.

The module docstring also announces results on the generic fibre of a dominant morphism of irreducible schemes; the file contains none of these.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/GenericFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 2 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.apply_genericPoint_eq_genericPoint`, `AlgebraicGeometry.irreducibleSpace_fiber_apply_genericPoint`, `AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_le`, `AlgebraicGeometry.topologicalKrullDim_fiber_genericPoint_le`, `AlgebraicGeometry.topologicalKrullDim_fiber_genericPoint_le_of_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
