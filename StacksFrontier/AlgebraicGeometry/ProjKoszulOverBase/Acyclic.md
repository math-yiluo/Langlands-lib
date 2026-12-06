# Acyclicity of the coordinate Koszul complex after pullback

Module `StacksFrontier.AlgebraicGeometry.ProjKoszulOverBase.Acyclic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On polynomial projective space `Proj A[T₀, …, Tₙ]` over a commutative ring `A`, every twisting sheaf `𝒪(d)` is invertible, since the polynomial ring is generated in degree one, and hence flat (`isFlat_twistingSheaf`). `isFlat_koszulTerm` deduces that every term of the Koszul complex of the coordinates is flat, by identifying the term, a finite direct sum of twists, with a finite coproduct. The complex is concentrated in degrees `0, …, n + 1`, so it is bounded above, and `kFlat_koszulComplex` concludes that it is K-flat.

The complex is acyclic (`ProjKoszulComplex.acyclic_koszulComplex`). Since the termwise inverse image of an acyclic K-flat complex is acyclic, `acyclic_pullback_koszulComplex` concludes that the termwise pullback of the Koszul complex along any morphism of schemes into this projective space is still acyclic, without assuming the morphism flat.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjKoszulOverBase/Acyclic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
