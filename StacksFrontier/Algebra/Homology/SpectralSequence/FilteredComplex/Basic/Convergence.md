# Existence and convergence of filtered-complex spectral sequences

Module `StacksFrontier.Algebra.Homology.SpectralSequence.FilteredComplex.Basic.Convergence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `K : FilteredObject (CochainComplex A ℤ) ℤᵒᵖ` be a cochain complex in an abelian category `A` with a decreasing filtration by subcomplexes `FᵖK`. The subobjects `Fᵖ Kⁿ`, `Z_r(p, n) = Fᵖ Kⁿ ⊓ (dⁿ)⁻¹(F^(p+r) Kⁿ⁺¹)`, `D_r(p, n) = Z_(r-1)(p+1, n) ⊔ d(Z_(r-1)(p-r+1, n-1))` and `Fᵖ Hⁿ(K) = Im(Hⁿ(FᵖK) → Hⁿ(K))` are arguments pinned by equations to these formulas.

`exists_cohomologicalSpectralSequence` asserts that there are a spectral sequence `E` from page 0, isomorphisms `E_r(p, q) ≅ Z_r/(D_r ⊓ Z_r)` (with `n = p + q`) under which its differentials are induced by `d`, an identification of `E₀(p, q)` with `grᵖ K` in degree `n` compatible with the projection and the differentials, and some isomorphism `E₁(p, q) ≅ Hⁿ(grᵖ K)`. For any `E` so presented, `exists_iso_homology_page_of_mem_cycles` identifies the cohomology of `E_r` at `(p, q)` with `E_(r+1)(p, q)`, sending the class of a representative in `Z_(r+1)` to its class.

`exists_iso_stablePage_of_eq_sup`, and its choice `stablePageIsoGradedPiece`: if `Z` and `B` are the greatest lower bound and the least upper bound of the families of stable cycles and boundaries and equal `Ker(dⁿ) ⊓ Fᵖ Kⁿ ⊔ F^(p+1) Kⁿ` and `Im(dⁿ⁻¹) ⊓ Fᵖ Kⁿ ⊔ F^(p+1) Kⁿ`, then `Z/(B ⊓ Z) ≅ grᵖ Hⁿ(K)`, compatibly with the maps from the cycles lying in `Fᵖ Kⁿ`.

The two convergence theorems take `E` as a hypothesis, with its pages identified with `Z_r/(D_r ⊓ Z_r)` and nothing required of its differentials. `isBounded_and_converges_of_isDegreewiseFinite`, for a filtration finite in each degree, gives: for each `n`, finitely many nonzero `E₀(p, n - p)`; indices `a ≤ b` with `Fᵃ Hⁿ(K) = ⊤` and `Fᵇ Hⁿ(K) = ⊥`; for each `(p, q)`, `d_r` out of it vanishes for large `r`; the stable families have the two bounds above; and a weak Serre class containing every term of one page contains every `Hⁿ(K)`. `isBounded_and_converges_of_eventually_isZero_of_eventually_isIso` assumes instead, for each `n`, `Hⁿ(FᵖK) = 0` for large `p` and `Hⁿ(FᵖK) → Hⁿ(K)` invertible for small `p`. It gives the same conclusions, except that finiteness is for `E₁` (page zero need not be bounded) and the Serre-class statement is replaced by the comparison `Z/(B ⊓ Z) ≅ grᵖ Hⁿ(K)` above, for every `p` and `n`.

The module docstring also announces the subquotient of Tag 012Q as data, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [012W](https://stacks.math.columbia.edu/tag/012W) | `isBounded_and_converges_of_isDegreewiseFinite` |  |
| [0BK5](https://stacks.math.columbia.edu/tag/0BK5) | `isBounded_and_converges_of_eventually_isZero_of_eventually_isIso` |  |
| [012M](https://stacks.math.columbia.edu/tag/012M) | `exists_cohomologicalSpectralSequence` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 11.2.4 | `isBounded_and_converges_of_isDegreewiseFinite` | special case |
| EGA | 0 13.6.4 | `isBounded_and_converges_of_eventually_isZero_of_eventually_isIso` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/Basic/Convergence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 13 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
