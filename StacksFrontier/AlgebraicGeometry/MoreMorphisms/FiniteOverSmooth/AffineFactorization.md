# A quasi-finite factorization through a smooth affine chart

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineFactorization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : X → S locally of finite type and a point x whose fibre has local dimension n at x (`stacksTopologicalKrullDimAt`), `exists_quasiFinite_over_affineSpace` gives an open immersion ι : X₀ → X with a point x₀ over x, and morphisms π₀ : X₀ → Y₀ and Y₀ → S with ι ≫ f = π₀ ≫ (Y₀ → S). The map Y₀ → S is smooth of relative dimension n, while π₀ is locally of finite type and x₀ is isolated in its fibre. The residue field of Y₀ at π₀(x₀) is purely transcendental over that of S at f(x). In the proof, X₀ is a basic open of an affine open of X and Y₀ is affine n-space over a basic open of an affine open of S; `exists_quasiFinite_over_affineSpace_of_isAffineOpen` is the same statement for given affine opens U ∋ f(x) and V ∋ x with V ⊆ f⁻¹U.

The proof transfers the local fibre dimension to the ring map on affine charts, then takes the polynomial factorization supplied by the algebraic statement `Algebra.exists_quasiFinite_mvPolynomial_away_purelyTranscendental` (Tag 0520 with a purely transcendental residue field extension at the contracted prime). Localization and residue-field comparison lemmas transport the algebraic conclusion back to the schemes, through `purelyTranscendental_of_ringEquiv`. This is the quasi-finite preliminary step for Tag 052E, not yet the finite factorization after an elementary étale neighbourhood.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/AffineFactorization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
