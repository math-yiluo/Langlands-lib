# Monoidal structure on D_QCoh

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedMonoidal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X, `Stacks.Duality.quasiCoherent_isMonoidal` expresses that complexes with quasi-coherent cohomology are closed under derived tensor product and contain 𝒪_X[0]. `Stacks.Duality.quasiCoherentDerivedMonoidal` equips this full subcategory with the monoidal structure induced by `Scheme.Modules.canonicalDerivedMonoidal` on the locally small model of D(𝒪_X), transported along `quasiCoherentCurriedTensorIso`. The comparison has identity components and is natural by the formulas for the lifted tensor on morphisms in each variable. The resulting tensor is `quasiCoherentDerivedTensor` and its unit is `DerivedPushforward.derivedStructureSheaf`; the two lemmas stating this, which the module docstring lists, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/QuasiCoherentDerivedMonoidal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 5 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Duality.curriedTensor_quasiCoherentDerivedMonoidal`, `Stacks.Duality.tensorUnit_quasiCoherentDerivedMonoidal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
