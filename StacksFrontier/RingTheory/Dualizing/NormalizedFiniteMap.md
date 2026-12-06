# Normalization under finite local coinduction

Module `StacksFrontier.RingTheory.Dualizing.NormalizedFiniteMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite local homomorphism `A → B` of commutative Noetherian local rings and a normalized dualizing complex `K` over `A`, `isNormalizedDualizingComplex_derivedHom` proves that `RHom_A(B,K)` is normalized dualizing over `B`. This includes surjections.

`exists_residueField_retraction` splits `k_A → k_B` over `A`, so `exists_single_residueField_hom_ne_zero` obtains a nonzero map `k_B[0] → K` in `D(A)` by composing the retraction with the adjoint of the normalization isomorphism. Finite coinduction first gives a dualizing complex over `B`, whose coinduction to `k_B` is a shift of `k_B[0]`. Composition and adjunction transport the nonzero map into this shift and force its index to be zero.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AX1](https://stacks.math.columbia.edu/tag/0AX1) | `isNormalizedDualizingComplex_derivedHom` |  |
| [0A7N](https://stacks.math.columbia.edu/tag/0A7N) | `isNormalizedDualizingComplex_derivedHom` | the surjective case, a surjection of local rings being a finite local homomorphism |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/NormalizedFiniteMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
