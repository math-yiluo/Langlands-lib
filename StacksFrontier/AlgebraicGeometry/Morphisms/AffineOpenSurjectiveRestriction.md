# A surjective restriction above a smaller affine open

Module `StacksFrontier.AlgebraicGeometry.Morphisms.AffineOpenSurjectiveRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be an open map of schemes, `V` an open of `X` containing a point `x`, and `A` an open of `S` containing `f x`. `Stacks.Morphisms.exists_affineOpen_le_surjective_on_restriction` gives an affine open `W ≤ A` containing `f x` such that the open `V ∩ f⁻¹(W)` of `f⁻¹(W)` maps onto `W` under the restriction `f ∣_ W`; the conclusion is stated as surjectivity of `(((f ⁻¹ᵁ W).ι ⁻¹ᵁ V).ι ≫ (f ∣_ W)).base`. The proof chooses `W` from the basis of affine opens inside the open set `f(V) ∩ A`; every point of `W` then has a preimage in `V`, which lies in `f⁻¹(W)`. Neither `V` nor `f` is assumed affine.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/AffineOpenSurjectiveRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
