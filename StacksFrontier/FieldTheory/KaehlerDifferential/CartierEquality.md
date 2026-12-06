# Cartier's equality and the Jacobi–Zariski sequence for fields

Module `StacksFrontier.FieldTheory.KaehlerDifferential.CartierEquality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finitely generated field extension K/k (`Algebra.EssFiniteType k K`), Cartier's equality `trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent` states that Ω[K⁄k] and `Algebra.H1Cotangent k K` are finite-dimensional over K and that, in ℤ, `trdeg(K/k) = dim Ω[K⁄k] − dim H1Cotangent k K`. The proof chooses a global complete intersection k-algebra with fraction field K, after localizing at one element, and computes the rank difference from a relative presentation of it, whose number of variables minus relations is the transcendence degree.

For a tower of fields M/L/K, `jacobiZariski_exact_of_fieldExtensions` gives the exact sequence `0 → M ⊗[L] H₁(L/K) → H₁(M/K) → H₁(M/L) → M ⊗[L] Ω[L⁄K] → Ω[M⁄K] → Ω[M⁄L] → 0`, stated as injectivity of the first map, exactness at each inner term and surjectivity of the last map. No finiteness hypothesis is needed; injectivity at the left goes through a perfect prime field, over which the fields are formally smooth.

For a commutative square of fields k → K, k → k', K → K', k' → K' with k'/k and K'/K finitely generated, `finrank_ker_sub_finrank_coker_kaehlerDifferential_map_sub_h1Cotangent_map_of_essFiniteType` considers the canonical maps `α : K' ⊗[K] Ω[K⁄k] → Ω[K'⁄k']` and `β : K' ⊗[K] H1Cotangent k K → H1Cotangent k' K'`. Their kernels and cokernels are finite-dimensional, and `dim ker α − dim coker α − dim ker β + dim coker β = trdeg(k'/k) − trdeg(K'/K)`. The proof factors α and β through the cotangent modules of K'/k, uses the two Jacobi–Zariski sequences for k ⊆ k' ⊆ K' and k ⊆ K ⊆ K', and Cartier's equality for k'/k and K'/K. `finrank_ker_sub_finrank_coker_kaehlerDifferential_map_sub_h1Cotangent_map` is the special case with k' and K' of finite type as algebras, where both extensions are finite.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07E1](https://stacks.math.columbia.edu/tag/07E1) | `trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent` |  |
| [07E2](https://stacks.math.columbia.edu/tag/07E2) | `jacobiZariski_exact_of_fieldExtensions` |  |
| [07E3](https://stacks.math.columbia.edu/tag/07E3) | `finrank_ker_sub_finrank_coker_kaehlerDifferential_map_sub_h1Cotangent_map_of_essFiniteType` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 21.7.1 | `finite_differentials_of_essFiniteType` | finite rank of Ω¹_{L/K} |
| EGA | 0 21.7.1 | `finite_h1_of_essFiniteType` | finite rank of Υ_{L/K} |
| EGA | 0 21.7.1 | `cartier_rank_identity` |  |
| EGA | 0 21.7.1 | `trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent` |  |
| EGA | 0 21.7.2 | `trdeg_eq_finrank_kaehlerDifferential_sub_finrank_h1Cotangent` | special case |
| EGA | 0 21.7.1 | `finrank_ker_sub_finrank_coker_kaehlerDifferential_map_sub_h1Cotangent_map_of_essFiniteType` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/FieldTheory/KaehlerDifferential/CartierEquality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 6 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
