# The stalk at a maximal specialization point of a reduced scheme

Module `StacksFrontier.AlgebraicGeometry.ComponentMultiplicity.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a reduced scheme X and `x ∈ X` maximal in the specialization order, `AlgebraicGeometry.isField_stalk_of_isMax` proves that `𝒪_(X, x)` is a field. Maximality in this order gives coheight zero and hence Krull dimension zero for the stalk; a reduced local ring of Krull dimension zero is a field. Maximality here means that x has no strict generalizations, not that x is a closed point. No Noetherian hypothesis is imposed. The statement that this local ring has length one, which the module docstring announces, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ComponentMultiplicity/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.length_stalk_eq_one_of_isMax`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
