# Functoriality and scalar homotopies for Koszul complexes

Module `StacksFrontier.RingTheory.Koszul.Functoriality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring R, this file relates Koszul differentials for compatible linear functionals and gives a homotopy formula for scalar multiplication.

- `exteriorMap` is the exterior-algebra map induced by an R-linear map ψ from E to E′. Given functionals φ and φ′ with φ′ ∘ ψ = φ, `koszul_map_comm` shows that this map intertwines contraction by φ and by φ′.
- `koszul_scalar_eq_homotopy` gives the identity φ(e) · a = d(e ∧ a) + e ∧ d(a) for e in E and a in its exterior algebra. Left exterior multiplication by e gives the null-homotopy formula.
- `Koszul.seqComplex_mulVec_iso` proves that a finite sequence f and its transform by an invertible square matrix x have isomorphic Koszul chain complexes.

The contraction rule on a product with a generator gives the scalar identity and the generator step of the functoriality proof. For the chain isomorphism, the transpose of x identifies the two defining functionals, and its exterior powers give the degreewise isomorphisms.

Functoriality and the homotopy formula are stated as pointwise identities on the exterior algebra. The matrix result asserts existence of a chain isomorphism via `Nonempty`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0624](https://stacks.math.columbia.edu/tag/0624) | `koszul_map_comm` |  |
| [0626](https://stacks.math.columbia.edu/tag/0626) | `koszul_scalar_eq_homotopy` |  |
| [0625](https://stacks.math.columbia.edu/tag/0625) | `seqComplex_mulVec_iso` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 1.1.5 | `koszul_map_comm` |  |
| EGA | III 1.1.7 | `koszul_scalar_eq_homotopy` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/Functoriality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
