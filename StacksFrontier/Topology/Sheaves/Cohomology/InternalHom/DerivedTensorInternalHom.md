# The derived tensor product as a monoidal structure, and evaluation of derived internal Hom

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedTensorInternalHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`), with sheafification of abelian sheaves on its opens, `WEqualsLocallyBijective`, and an additive tensor product of 𝒪_X-modules with total tensor complexes for all pairs of complexes; the derived category is the one of the local instance `HasDerivedCategory.standard`.

- `derivedTensorAsSiteDatum`: the derived tensor product `canonicalDerivedTensorProduct` of the site of opens, with the same bifunctor and comparisons, written as a datum of the structure `Stacks.DerivedTensor.RingedSite.DerivedTensorProduct`.
- `derivedTensorMonoidalIso`: the tensor bifunctor of the monoidal structure `DerivedMonoidal.derivedMonoidal` on D(𝒪_X) of Tag 0FPT is isomorphic to `derivedTensor`.
- `derivedMonoidalStructure`: a monoidal structure on D(𝒪_X) whose tensor product is `derivedTensor` itself, with unit 𝒪_X in degree zero, obtained by transporting the structure of Tag 0FPT along this isomorphism (`reseat`). It is a definition marked `instance_reducible`, not an instance.
- `derivedSheafHomCounit Rc L M`: the evaluation RSheafHom(L, M) ⊗^L L → M, the image of the identity of RSheafHom(L, M) under the bijection Hom(K, RSheafHom(L, M)) ≃ Hom(K ⊗^L L, M) of Tag 08DI.

The module docstring announces the morphism RSheafHom(K, K') ⊗^L RSheafHom(M, M') → RSheafHom(K ⊗^L M, K' ⊗^L M') of Tag 0FXP, the symmetric structure and an equality of tensor bifunctors; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedTensorInternalHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 4 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.curriedTensor_derivedMonoidalStructure`, `Stacks.SheafOfModules.derivedSheafHomTensorMap`, `Stacks.SheafOfModules.derivedSymmetricStructure`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
