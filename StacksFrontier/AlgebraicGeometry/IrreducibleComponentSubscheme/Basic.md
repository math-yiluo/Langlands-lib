# A dimension-order bound below one

Module `StacksFrontier.AlgebraicGeometry.IrreducibleComponentSubscheme.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The lemma `StacksTag09NX.le_zero_of_lt_one` proves that an element x of `WithBot ℕ∞`, the type of values of `topologicalKrullDim`, with x < 1 satisfies x ≤ 0. The bottom case is immediate, and an element of ℕ∞ strictly below one is zero.

The ample invertible sheaves on the irreducible components of a scheme of dimension at most one, and the other results announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/IrreducibleComponentSubscheme/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `StacksTag09NX.compactSpace_of_isClosedImmersion`, `StacksTag09NX.exists_isAmple_of_topologicalKrullDim_le_one`, `StacksTag09NX.exists_isAmple_subscheme_vanishingIdeal_irreducibleComponent`, `StacksTag09NX.isAffine_of_subsingleton`, `StacksTag09NX.isIntegral_subscheme_vanishingIdeal_of_isIrreducible`, `StacksTag09NX.isNoetherian_subscheme`, `StacksTag09NX.isSeparated_of_isClosedImmersion`, `StacksTag09NX.subsingleton_of_topologicalKrullDim_le_zero`, `StacksTag09NX.topologicalKrullDim_le_of_isClosedImmersion`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 2 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
