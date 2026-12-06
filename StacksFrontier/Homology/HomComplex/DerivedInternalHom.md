# Canonical maps for derived internal Hom

Module `StacksFrontier.Homology.HomComplex.DerivedInternalHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the derived category of modules over a commutative ring R (with `[HasDerivedCategory (ModuleCat R)]`), `DerivedInternalHom.Model` fixes the derived tensor product and internal Hom of `derivedHomAdjunction`, with the additive `homEquiv` and the currying isomorphism `curryingIso`. `evaluation` and `coevaluation` are transposes of identity morphisms. `composition` maps RHom(L, M) ⊗ᴸ RHom(K, L) to RHom(K, M), by applying internal Hom to evaluation, then transposing with inverse currying and the adjunction. `diagonal` maps K ⊗ᴸ RHom(M, L) to RHom(M, K ⊗ᴸ L) using coevaluation followed by composition.

`canonicalMapLaws` proves the six equations of `CanonicalMapLaws`: naturality of composition in its source and target, dinaturality in its middle object, and naturality of the diagonal in each of its three variables. The composition laws use naturality of the derived Hom adjunction and of inverse currying; inverse currying naturality is obtained by conjugating the forward squares. The diagonal laws follow from the composition laws and from `coevaluation_naturality_left` and `coevaluation_dinaturality` (coevaluation is natural in K and dinatural in L). These equations do not assert that the diagonal is invertible.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/DerivedInternalHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
