# Right adjoints to derived direct image from a generating family

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.WeakGeneration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X ⟶ Y be a morphism of schemes such that Rf_* preserves quasi-coherent cohomology (the hypothesis `hpush`), so that it restricts to a functor D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y); the derived categories are the locally small models. `isLeftAdjoint_quasiCoherentDerivedPushforward_of_generating` assumes this functor preserves coproducts indexed by types of the scheme universe and the source has a family (Eᵢ), indexed by such a type, satisfying two conditions. Every nonzero object receives a nonzero map from some Eᵢ; every map Eᵢ ⟶ ⨁_{n ∈ ℕ} Kₙ factors through ⨁ₙ E_{j(n)} via a sum of maps E_{j(n)} ⟶ Kₙ. Brown representability in the form of Tag 0GYH gives a right adjoint to the derived direct image. Compactness of the Eᵢ is not assumed.

`isLeftAdjoint_quasiCoherentDerivedPushforward_of_generating_of_qcqs` supplies coproduct preservation for quasi-compact and quasi-separated f. `isLeftAdjoint_qcqsQuasiCoherentDerivedPushforward_of_generating` also supplies preservation of quasi-coherent cohomology when Y is quasi-compact. Even in this case the generating family and both of its properties are hypotheses.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/WeakGeneration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
