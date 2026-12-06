# Transport of base-change invertibility along isomorphisms of the corners

Module `StacksFrontier.AlgebraicGeometry.AffineBaseChangeIso.Corner`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative square of schemes with horizontal arrows `g' : X' ⟶ X`, `g : S' ⟶ S` and vertical arrows `f'`, `f`, the base-change map at a module `F` on `X` is `g^* f_* F ⟶ f'_* (g')^* F`. `isEquivalence_pullback` says that the inverse image along an isomorphism of schemes is an equivalence. Hence, if both horizontal arrows are isomorphisms, the adjunction unit and counit in the three-factor form of the base-change map are isomorphisms, as is its middle factor comparing composite pushforwards: this is `isIso_baseChangeNatTrans_of_isIso`.

`isIso_baseChangeNatTrans_of_cornerIso` transports invertibility from a model square to a given square with compatibly isomorphic corners. If `b : X₂ ⟶ X₁` identifies the upper-right corners from the model to the given square, the hypothesis is invertibility on the model at `b^*F`, and the conclusion is invertibility on the given square at `F`. The proof pastes a square of isomorphisms horizontally on each side of the model square, the left one by `isIso_baseChangeNatTrans_pasteLeft`, then substitutes the equalities of the resulting horizontal arrows with the given ones. No cartesian, affine, or quasi-coherence assumption enters this transport.

The module docstring also lists a three-factor formula for the base-change morphism as a result of this file; the file uses `AffineBaseChangeLocality.baseChangeNatTrans_app_eq` from another module instead.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/Corner.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
