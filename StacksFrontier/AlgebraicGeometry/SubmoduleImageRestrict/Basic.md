# Sheaf images under open restriction and isomorphic sources

Module `StacksFrontier.AlgebraicGeometry.SubmoduleImageRestrict.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion `f : Y ⟶ X` and a morphism of modules `φ : A ⟶ F`, `restrictTo_ofHom` identifies the restriction `restrictTo f (ofHom φ)` of the submodule of sections locally in the image of `φ` with `ofHom` of the restriction of `φ` to `Y`. Membership means that local lifts exist near every point. The open immersion transports these neighbourhoods in both directions, and naturality of `φ` permits shrinking the lifts. No monomorphism hypothesis is needed here.

If `φ : A ⟶ F` and `ψ : B ⟶ F` are monomorphisms and `e : A ≅ B` satisfies `e.hom ≫ ψ = φ`, `ofHom_eq_of_iso` gives `ofHom φ = ofHom ψ`: for monomorphisms, the local image is the sectionwise image, and the isomorphism is surjective on sections. `restrictTo_ofHom_eq_of_iso` combines the two: for `ψ : H ⟶ F` with monomorphic restriction to `Y`, a monomorphism `φ : A ⟶ F|_Y` and `e : H|_Y ≅ A` with `e.hom ≫ φ` equal to the restriction of `ψ`, it gives `restrictTo f (ofHom ψ) = ofHom φ`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SubmoduleImageRestrict/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
