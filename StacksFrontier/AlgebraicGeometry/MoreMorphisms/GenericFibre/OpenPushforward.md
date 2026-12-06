# Transporting a geometrically irreducible restriction from an affine chart

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.OpenPushforward`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ Spec R`, let `W` be an open of `Spec R` and `e : W ≅ Spec A`. If, for a nonempty open `V` of `Spec A`, the restriction `(f ∣_ W ≫ e.hom) ∣_ V` is geometrically irreducible, `exists_open_geometricallyIrreducible_of_restrictIsoSpec` produces a nonempty open `V'` of `Spec R` with `f ∣_ V'` geometrically irreducible. No other hypothesis on `f` is needed. The open is the image in `Spec R` of `e⁻¹(V)`; the proof identifies each fibre of `f` over it with a fibre of the transported morphism, through the open immersion of `W` and the isomorphism `e`. `Scheme.Γevaluation_residueFieldCongr_inv` records that evaluating global sections at a point is unchanged when the point is replaced by an equal one.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/OpenPushforward.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
