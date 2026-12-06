# Segre embedding conditional on the product isomorphism

Module `StacksFrontier.AlgebraicGeometry.SegreGlue.Product`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`segreProd n m` is the morphism from `projSegre (ULift ℤ) (Fin (n + 1)) (Fin (m + 1))`, the Proj of the Segre ring, to `projectiveSpaceOver m (projectiveSpaceAtUniverse n)`, the fibre product over the terminal scheme of the integral models of ℙⁿ and ℙᵐ. It is the `pullback.lift` of the glued projections `projLeftGlued` and `projRightGlued`; the canonical gradings are supplied inside the definition.

If `segreProd n m` is an isomorphism, `absoluteSegre_of_isIso_segreProd` gives `AbsoluteSegre n m`, by composing the inverse with the closed immersion `absoluteSegreHom` (through `absoluteSegre_of_projSegreIso`). `exists_segreEmbedding_of_isIso_segreProd` then gives, for every scheme `S`, a closed immersion `ℙⁿ_S ×_S ℙᵐ_S ⟶ ℙ^{nm+n+m}_S` over `S` (Tag 01WD). The isomorphism hypothesis is not discharged here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SegreGlue/Product.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
