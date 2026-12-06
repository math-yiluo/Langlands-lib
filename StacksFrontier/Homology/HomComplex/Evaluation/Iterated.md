# Isomorphism criteria for iterated derived Hom evaluation

Module `StacksFrontier.Homology.HomComplex.Evaluation.Iterated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring R, for K, L, M in D(R), the evaluation map RHom(L,M)⊗ᴸK→RHom(RHom(K,L),M), the morphism chosen from `exists_evaluationToIteratedDerivedHom`, is an isomorphism when K is perfect, or when K is pseudo-coherent, L is bounded below, and M has finite injective dimension (`evaluationToIteratedDerivedHom_isIso`, with the two cases as one disjunctive hypothesis). The proof chooses projective and injective models with the required bounds and applies the corresponding complex-level evaluation isomorphism.

Another criterion, `evaluationToIteratedDerivedHom_isIso_of_truncLE_pseudoCoherent`, assumes finite injective dimension of both L and M, finite Tor amplitude of RHom(L,M), and pseudo-coherence of every upper truncation of K. For a fixed cohomological degree the bounds allow replacement of K by a sufficiently high upper truncation. The comparison at that truncation is invertible by the first criterion; the truncation triangle and the cohomology bounds give invertibility in the original degree.

The bounds used along the way are stated separately. If F is strictly ≥ a and G strictly ≤ b, the Hom complex Hom(F,G) is strictly ≤ b−a (`homComplexR_isStrictlyLE`); if F is strictly ≤ a and G strictly ≥ b, it is strictly ≥ b−a (`homComplexR_isStrictlyGE`). For Y of injective amplitude in [a,b], RHom(X,Y) is ≤ b−n when X is ≥ n (`derivedHom_isLE_of_isGE_of_injectiveAmplitude`) and ≥ a−n when X is ≤ n (`derivedHom_isGE_of_isLE_of_injectiveAmplitude`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A68](https://stacks.math.columbia.edu/tag/0A68) | `evaluationToIteratedDerivedHom_isIso` |  |
| [0A69](https://stacks.math.columbia.edu/tag/0A69) | `evaluationToIteratedDerivedHom_isIso_of_truncLE_pseudoCoherent` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 7.1 | `derivedHom_isLE_of_isGE_of_injectiveAmplitude` | Upper half of 7.1 b) |
| SGA | 6 I 7.1 | `derivedHom_isGE_of_isLE_of_injectiveAmplitude` | Lower half of 7.1 b) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/Evaluation/Iterated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
