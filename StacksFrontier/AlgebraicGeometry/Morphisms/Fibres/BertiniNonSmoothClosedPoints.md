# The Jacobson property of the ambient scheme of a divisor family

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniNonSmoothClosedPoints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let D be a `FamilyDivisors` datum over a field k, with ambient scheme X and structure map `X → Spec k`. If this map is locally of finite type, `Stacks.Bertini.FamilyDivisors.jacobsonSpace_X` proves that X is a Jacobson space by specializing the Jacobson-space theorem for locally finite-type morphisms to the spectrum of a field. Smoothness is not a hypothesis. The module docstring announces fibre bounds for the non-smooth locus of the universal family; the file does not contain them.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 10.4.7 | `jacobsonSpace_X` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniNonSmoothClosedPoints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.Bertini.FamilyDivisors.exists_nonempty_opens_subset_smoothLocus_of_closed_fiber_le`, `Stacks.Bertini.FamilyDivisors.fiber_nonSmoothToX_le_of_isClosed_singleton`, `Stacks.Bertini.FamilyDivisors.isClosed_nonSmooth_over`, `Stacks.Bertini.FamilyDivisors.jacobsonSpace_nonSmoothSubscheme`, `Stacks.Bertini.FamilyDivisors.jacobsonSpace_universalDivisorScheme`, `Stacks.Bertini.FamilyDivisors.locallyOfFiniteType_nonSmoothToX`, `Stacks.Bertini.FamilyDivisors.smooth_specializedDivisor_forGeneral_of_closed_fiber_le`, `Stacks.Bertini.FamilyDivisors.topologicalKrullDim_fiber_nonSmoothToX_le_of_closedPoints`, `Stacks.Bertini.FamilyDivisors.topologicalKrullDim_fiber_nonSmoothToX_le_of_subset`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
