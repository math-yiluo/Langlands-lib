# Naturality of explicit DG module cohomology

Module `StacksFrontier.Algebra.DifferentialGraded.Module.HomCohomologyNatural`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For right DG modules over a DG algebra A over a commutative ring R, a DG map g : X → Y induces `DifferentialGradedModule.gradedCocyclesMap` on degree-n cocycles by restricting its homogeneous component, and `gradedCohomologyMap` on Zⁿ/Bⁿ because this restriction sends boundaries to boundaries (`gradedCoboundaries_le_comap`).

The comparison between cochain-complex cycles and Zⁿ is characterized by its compatibility with inclusions into degree n (`gradedCyclesIso_hom_subtype`), while the cohomology comparison is characterized by compatibility with the projection from cycles. Monomorphism cancellation for the former and epimorphism cancellation for the latter give `gradedCyclesIso_naturality` and `gradedCohomologyIso_naturality`. The explicit quotient and its induced maps give `gradedCohomologyFunctor` to R-modules; `gradedCohomologyFunctorIso` identifies it naturally with homology after forgetting to cochain complexes. The functors here have source the DG module category.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/HomCohomologyNatural.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
