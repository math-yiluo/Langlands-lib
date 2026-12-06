# Tracking multiplication by the target ring through the Hom models

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomothety.BLinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : A →+* B` be a homomorphism of commutative rings and `ω` an object of `D(A)` represented by a bounded-below complex `I` of injectives. The file shows that multiplication by `b ∈ B` on `RHom_A(B, ω)` in `D(B)` passes through the comparisons that identify `RHom_A(B, ω)`, after restriction of scalars, with the internal derived Hom `RHom_A(B[0], ω)`; there it becomes the dual of multiplication by `b` on `B[0]` (`Dualizing.targetMul`, multiplication by `b` as an `A`-linear endomorphism of `B`).

## Main results

- `Dualizing.coextendScalarsHomLinearEquiv_smul`: on `Hom_A(B, M)` the `B`-action is precomposition with multiplication by `b` (this uses commutativity of `B`).
- `Dualizing.coextendComplexIsoHomComplexSingle_smul`, `Dualizing.restrictScalarsDerivedHomModelIso_smul`: the same on the degreewise coextension `Hom_A(B, I)` and on its comparison with `RHom_A(B, ω)`.
- `Dualizing.restrictScalarsDerivedHomIso_smul` (`A` Noetherian): the `B`-action on `RHom_A(B, ω)` corresponds under `restrictScalarsDerivedHomIso` to `RHom(b, ω)` on `RHom_A(B[0], ω)`; the last step is naturality of the K-injective Hom model in its first variable.
- `Dualizing.exists_endAddEquiv_hom_derivedTensorUnit`: if `A` is Noetherian, `f` is finite and `ω` is dualizing, there is an additive equivalence `End_{D(B)}(RHom_A(B, ω)) ≃ Hom_{D(A)}(𝟙, B[0])` carrying `b • φ` to the image of `φ` followed by multiplication by `b`. It composes the adjunction of Stacks Tag 0A70, `restrictScalarsDerivedHomIso`, the description of morphisms out of the tensor unit, and biduality at `B[0]` (which has finite cohomology), each step being `B`-equivariant by the results above and `bidualityMor_naturality`.

`Dualizing.square_inv`, `Dualizing.comp_square_right` and `Dualizing.postcompAddEquiv` are small categorical helpers.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomothety/BLinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
