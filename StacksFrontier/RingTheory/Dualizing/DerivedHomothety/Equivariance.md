# Naturality of the Hom comparisons used in equivariance

Module `StacksFrontier.RingTheory.Dualizing.DerivedHomothety.Equivariance`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Naturality statements for two comparisons of derived Hom over a commutative ring `R`, needed to follow a ring action along them.

- `Dualizing.homUnitAddEquiv`: for a derived tensor–Hom adjunction `d` with unit `1` and left unitor, `Hom(1, RHom(X, ω)) ≃ Hom(X, ω)` (transpose, then the left unitor). `Dualizing.homUnitAddEquiv_naturality`: assuming the unitor is natural, precomposition with `ψ : X' ⟶ X` on the right corresponds to postcomposition with `RHom(ψ, ω)` on the left.
- `Dualizing.derivedInternalHomModelIso₂_naturality_left`: let `I` be a bounded-below complex of injective `R`-modules. If `φ : X' ⟶ X` in `D(R)` corresponds to a chain map `g : L' ⟶ L` under chosen isomorphisms `X ≅ L`, `X' ≅ L'`, then the model isomorphism `derivedInternalHomModelIso₂` carries `RHom(φ, I)` to precomposition with `g` on Hom complexes. The model is a composite of four isomorphisms (the K-injective model over `ULift R`, restriction of scalars through localization, the Hom complex under restriction along `ULift R ≃+* R`, and the scalar-equivalence unit); each square commutes and `Dualizing.paste₄` pastes them.

Auxiliary: `Dualizing.precompAddEquiv` (precomposition with an isomorphism, additively), `Dualizing.precomp_postcomp_comm` (pre- and postcomposition on Hom complexes commute), `Dualizing.homComplexCongrIso₂_naturality_left`, `Dualizing.homComplexRestrictScalarsIso₂_naturality_left`, `Dualizing.homComplexFunctorMapPair`, and `Dualizing.scalarsUp`, `Dualizing.scalarsDown`, restriction of scalars along `ULift R ≃+* R` and its inverse.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DerivedHomothety/Equivariance.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
