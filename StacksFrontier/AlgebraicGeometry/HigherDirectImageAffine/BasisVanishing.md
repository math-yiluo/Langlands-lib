# Sheafification of a presheaf that vanishes on a basis

Module `StacksFrontier.AlgebraicGeometry.HigherDirectImageAffine.BasisVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The declarations live in the namespace `Stacks.Topology.BasisVanishing`; `X : TopCat.{u}` throughout.

`eq_zero_of_isZero_on_basis`: let `P Q : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}` with `Q` a sheaf, and let `B` be a basis of opens with `P(V)` a zero object for every `V ∈ B`. Then every morphism `φ : P ⟶ Q` is zero. A section of `P` over `W` is carried to a section of `Q` whose restrictions to a covering of `W` by members of `B` vanish, and separatedness of `Q` concludes.

`isZero_leftAdjoint_obj_of_unit_eq_zero`: for an adjunction `L ⊣ G` between preadditive categories with `G` preserving zero morphisms, if the unit vanishes at `P` then `L.obj P` is a zero object.

`isZero_sheafification_of_isZero_on_basis`: let `R` be a sheaf of rings on `X`, with sheafification of presheaves of abelian groups available and `WEqualsLocallyBijective` for `AddCommGrpCat.{u}`. If `P : PresheafOfModules R.obj` has underlying presheaf of abelian groups vanishing on a basis, then `(PresheafOfModules.sheafification (𝟙 R.obj)).obj P` is a zero object. The proof combines the two previous results for the sheafification adjunction.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HigherDirectImageAffine/BasisVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
