# Local rings of a Nagata scheme are Nagata

Module `StacksFrontier.AlgebraicGeometry.Curves.NodeStalkCharacterization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The theorem `isNagataRing_stalk_of_isNagataScheme` shows that each local ring of a Nagata scheme is Nagata. Choose an affine neighbourhood of the point. Its ring of sections is Nagata, and the stalk is its localization at the prime corresponding to the point. Nagata rings are stable under localization. The characterization of nodes by the delta invariant and the number of geometric branches, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Curves/NodeStalkCharacterization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.isNagataRing_stalk_of_locallyOfFiniteType`, `AlgebraicGeometry.ringKrullDim_stalk_le_topologicalKrullDim`, `Ring.deltaInvariant_eq_zero_of_isField`, `Stacks.Curves.isNodalAlgebra_stalk_iff_deltaInvariant_eq_one_and_two_geometricBranches`, `Stacks.Curves.isNode_of_forall_isOrdinaryDoublePoint`, `Stacks.Curves.ringKrullDim_eq_one_of_isReduced_of_deltaInvariant_eq_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
