# Terminal cases and étale locality of complete dévissage

Module `StacksFrontier.AlgebraicGeometry.Flatness.Devissage.EtaleNeighborhoodComplete`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Throughout, f : X → S is locally of finite type and F is a finite-type quasi-coherent module on X.

A one-step dévissage at x together with a map α from a free module of finite rank to the direct image of its module, invertible after pullback to the generic point of the distinguished fibre, gives a stage via `DevissageStage.ofOneStepDevissageAt`, pointed at x by `PointedDevissageStage.ofOneStepDevissageAt`. If α also has zero cokernel, `NonemptyCompleteDevissageAt.ofOneStepDevissageAt` gives a complete dévissage at x of length one.

For a point x outside the support of F, `exists_etaleNeighborhood_completeDevissageAt_of_notMem_supp` gives the empty complete dévissage, with the open complement of the support (`suppCompl`) as the source neighbourhood, on which F pulls back to zero (`isZero_pullback_suppCompl`). The base neighbourhood is the identity. The lemma `exists_etaleNeighborhood_completeDevissageAt_of_etaleNeighborhood` composes successive elementary étale neighbourhoods and transports the complete dévissage along the pullback identification. These are terminal cases and a locality step for Tag 05HR, not the general induction.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Devissage/EtaleNeighborhoodComplete.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
