# Two extensions of scalars across a pushout square of rings

Module `StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.PushoutComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let commutative rings `A`, `B`, `A'`, `B'` form a pushout with `B' ≅ B ⊗_A A'`, and let `M` be a `B`-module. A structural map from `M` exhibiting its target as an extension of scalars along `B ⟶ B'` also exhibits that target, after restricting scalars to `A'`, as an extension along `A ⟶ A'` (`isBaseChange_restrictScalars`). The proof transports the tensor product comparison along the equivalence supplied by the first extension of scalars.

By `bijective_of_isBaseChange`, two extensions of scalars of the same module along the same ring map are identified by any linear map compatible with both structural maps, which is therefore bijective. The map must equal the composite of the two equivalences with the tensor product, since both agree on the elements `1 ⊗ m`. `isIso_of_isPushout` combines the two for modules over objects of `CommRingCat`: the two extension hypotheses are expressed by invertibility of the transposes of the structural maps under extension of scalars, and the target of σ is identified with the `B'`-module by an isomorphism. The result makes the compatible comparison invertible; it does not construct the structural maps for a geometric square.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/PushoutComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
