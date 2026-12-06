# Limit cone for spectra of distinguished subalgebras

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.SpecCone`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let F be a diagram of commutative rings over a preorder K, P a predicate selecting ℤ-subalgebras of the stages, and τ a family of compatible maps from the stages into a ring B. The pairs of a stage and a selected subalgebra form a preorder, and τ restricts to the cocone `ringCocone` on these subalgebras. `Stacks.StageSubalgebra.specDiagramCone` is the cone with vertex Spec B over the spectra of the subalgebras, indexed by the order dual of the pairs; `Stacks.StageSubalgebra.specDiagramCone_app` identifies each leg with the spectrum of the corresponding leg of the ring cocone. Given that the ring cocone is colimiting, `Stacks.StageSubalgebra.isLimitSpecDiagramCone` makes this cone limiting: the spectrum functor turns the colimit into a limit over the opposite category, which is carried to the order dual by the canonical equivalence. The preorder, the rings and the schemes share one universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/SpecCone.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
