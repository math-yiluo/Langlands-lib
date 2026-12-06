# Diagrams of distinguished subalgebras and their spectra

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.StageDiagram`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a diagram F of commutative rings over a preorder K, and a property P of ℤ-subalgebras at each stage, the preorder `StageSubalgebra F P` of an imported file consists of the pairs (k, A) with P k A, with (k, A) ≤ (k′, A′) when k ≤ k′ and the transition carries A into A′. `Stacks.StageSubalgebra.stage` and `Stacks.StageSubalgebra.sub` give the two entries of a pair. `Stacks.StageSubalgebra.inclusionAlgHom` restricts and corestricts the transition to a ℤ-algebra map A → A′, computed on elements by `inclusionAlgHom_coe`, and `Stacks.StageSubalgebra.inclusionHom` is the same map in `CommRingCat`; identity and composition are checked on the underlying elements. `Stacks.StageSubalgebra.ringDiagram` uses these maps as a diagram of rings on the pairs, and `Stacks.StageSubalgebra.specDiagram` applies Spec to give a diagram of schemes on the order dual of the pairs. The instance `Stacks.StageSubalgebra.isAffineHom_specDiagram_map` records that its transitions, spectra of ring maps, are affine. The stages, the rings and the schemes share one universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/StageDiagram.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
