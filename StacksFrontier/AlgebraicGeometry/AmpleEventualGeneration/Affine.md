# An invertible module is of finite type

Module `StacksFrontier.AlgebraicGeometry.AmpleEventualGeneration.Affine`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On any scheme, an invertible module is finite locally free of rank one, hence of finite type. The theorem `Stacks.AmpleEventualGeneration.isFiniteType_of_isInvertibleModule` passes from the rank-one predicate to the finite locally free condition and then takes finite type.

No affineness or ampleness assumption is needed. The statements about generation by finitely many global sections and clauses (7) and (8) of Tag 01Q3 on an affine scheme, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AmpleEventualGeneration/Affine.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.AmpleEventualGeneration.epi_generatedSubobjectHom`, `Stacks.AmpleEventualGeneration.exists_isIso_generatedSubobject_arrow`, `Stacks.AmpleEventualGeneration.isEventuallyFinGenPowers_of_isAffine`, `Stacks.AmpleEventualGeneration.isEventuallyGloballyGenerated_of_isAffine`, `Stacks.AmpleEventualGeneration.isFinGenAfterSomeTwist_of_isAffine`, `Stacks.AmpleEventualGeneration.isFinGen_of_generatingSections`, `Stacks.AmpleEventualGeneration.isFinGen_of_isAffine`, `Stacks.AmpleEventualGeneration.isFinGen_tensorPowModule_of_isAffine`, `Stacks.AmpleEventualGeneration.isQuotientOfNegativeTwists_of_isAffine`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
