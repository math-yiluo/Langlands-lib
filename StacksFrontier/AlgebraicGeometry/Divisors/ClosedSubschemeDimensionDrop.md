# Topological Krull dimension of the image of a closed immersion

Module `StacksFrontier.AlgebraicGeometry.Divisors.ClosedSubschemeDimensionDrop`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed immersion `i : Z ↪ X` of schemes, `Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion` gives `topologicalKrullDim Z = topologicalKrullDim (Set.range i.base)`, with the subspace topology on the range. A closed immersion induces a homeomorphism onto that subspace and topological Krull dimension is invariant under homeomorphism. This is an equality with the dimension of the image; it uses no Noetherian hypothesis and does not assert a strict drop from the ambient dimension. The module docstring, and the title it gives the file, announce that drop for a closed subscheme through no generic point of a scheme with Noetherian underlying space, together with its nowhere-density criterion; none of these results is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Divisors/ClosedSubschemeDimensionDrop.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 1 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Divisors.isNowhereDense_iff_forall_genericPoints_notMem`, `Stacks.Divisors.isNowhereDense_range_of_forall_genericPoints_notMem`, `Stacks.Divisors.topologicalKrullDim_add_one_le_of_forall_genericPoints_notMem`, `Stacks.Divisors.topologicalKrullDim_le_of_forall_genericPoints_notMem`, `Stacks.Divisors.topologicalKrullDim_subscheme_add_one_le_of_forall_genericPoints_notMem`, `Stacks.Divisors.topologicalKrullDim_subscheme_le_of_forall_genericPoints_notMem`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
