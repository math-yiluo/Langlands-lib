# The dimension function of the field Chow situation

Module `StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a field k, `fieldChowSituation_dimensionFunction_eq_zero` (a simp lemma) states that the dimension function of the Chow situation `fieldChowSituation k` on Spec k is zero at every point; the proof is by definition. The module docstring also announces the group of r-cycles on a scheme-theoretic fibre, families of r-cycles on the fibres of a morphism X → S and the support of such a family with its membership criterion (Stacks 0H4U); none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Chow/RelativeCycles/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Chow.FamilyOfCycles`, `Stacks.Chow.FiberCycleGroup`, `Stacks.Chow.mem_supportOfFamily`, `Stacks.Chow.supportOfFamily`, `Stacks.Chow.trdeg_zero_of_surjective_algebraMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
