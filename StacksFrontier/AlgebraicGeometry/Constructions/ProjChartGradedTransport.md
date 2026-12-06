# Transporting graded sections along a module isomorphism

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjChartGradedTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an `ℕ`-graded ring A, let `ψ` be a datum of graded sections on a scheme T with module L, and let `β : L ≅ L′` be an isomorphism of modules. In `Stacks.AlgebraicGeometry.ProjChartFullGraded.GradedSections`, `congrModuleHom` sends a degree-n element a to `β^(⊗n)(ψ_n(a))`. The formula defines `congrModule` because the tensor-power maps respect section multiplication.

When `L, L′` are invertible, each corresponding nonvanishing open is unchanged (`nonvanishingOpenAt_congrModule`), and so is their union in positive degrees (`coveringOpen_congrModule`). The open comparison uses invariance of a section's nonvanishing locus under an isomorphism of its module. The transport along a morphism of schemes `j : T′ ⟶ T` and its nonvanishing opens, announced by the module docstring, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjChartGradedTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 6 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjChartFullGraded.GradedSections.nonvanishingOpenAt_pullback`, `Stacks.AlgebraicGeometry.ProjChartFullGraded.GradedSections.pullback`, `Stacks.AlgebraicGeometry.ProjChartFullGraded.GradedSections.pullbackHom`, `Stacks.AlgebraicGeometry.ProjChartFullGraded.GradedSections.pullbackHom_apply`, `Stacks.AlgebraicGeometry.ProjChartFullGraded.GradedSections.pullback_toFun`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
