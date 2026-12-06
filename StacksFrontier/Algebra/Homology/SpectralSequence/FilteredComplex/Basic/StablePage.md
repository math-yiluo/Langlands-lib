# The page turn and the stable page of a filtered complex

Module `StacksFrontier.Algebra.Homology.SpectralSequence.FilteredComplex.Basic.StablePage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cochain complex in an abelian category with degreewise subobjects decreasing in the filtration index, `FilteredComplexSpectralSequence.pageHomologyIso` identifies the homology of the page complex with the next page, by assembling the kernel and cokernel data. The class of a representative in `Z_(r+1)` is carried to its quotient class on that page. `spectralSequence` packages the resulting pages and page turns as a cohomological spectral sequence starting at page zero.

If the degreewise subobjects come from a filtration by subcomplexes, the zeroth page is the associated graded complex in each filtration degree, compatibly with the projections and differentials. In particular the first page at `(p,q)` is isomorphic to the cohomology of the `p`-th graded complex in degree `p+q`; the first-page comparison is stated as existence.

At fixed filtration degree `p` and total degree `n`, eventual vanishing of the deeper step cohomology in degree `n+1` gives the greatest lower bound for stable cycles, namely `(Ker(dⁿ) ⊓ Fᵖ Kⁿ) ⊔ F^(p+1) Kⁿ`. Eventual isomorphism from the earlier step cohomology in degree `n` to the ambient cohomology gives the least upper bound for stable boundaries, namely `(Im(dⁿ⁻¹) ⊓ Fᵖ Kⁿ) ⊔ F^(p+1) Kⁿ`. An adjacent step map surjective on degree-`n` cohomology and injective in degree `n+1` also forces the first-page numerator into the denominator. These rest on lemmas for a monomorphism of complexes that is injective or surjective on cohomology, such as `CochainComplex.pullback_eq_sup_kernel_of_mono_homologyMap`.

The Tag 012V theorem `CochainComplex.exists_iso_stablePage_iff_and_isGLB_isLUB_inducedFiltration_iff` takes as hypotheses any subobjects `Z` and `B` that are the two stable bounds, and maps from the filtered cycles satisfying the canonical equations; `E_∞` is written as the quotient of `Z` by `B ⊓ Z`, not built from `spectralSequence`. The stable quotient is isomorphic to the associated graded of cohomology compatibly with those maps exactly when both bounds equal the displayed cycle and boundary expressions. For the induced filtration on cohomology, separation and exhaustion are equivalent to the infimum and supremum of the filtered cocycles enlarged by ambient boundaries being the ambient boundaries and all cocycles, respectively. The proof reduces to the imported induced-filtration lemmas `weakly_converges_iff` and `sub_image_homologyMap`. This is a bidegree comparison, not a general abutment theorem.

The module docstring also announces Tag 012Q and the maps out of `Ker(dⁿ) ⊓ Fᵖ Kⁿ` as definitions; neither is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [012V](https://stacks.math.columbia.edu/tag/012V) | `exists_iso_stablePage_iff_and_isGLB_isLUB_inducedFiltration_iff` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/Basic/StablePage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 44 declarations of the source file 29 are kept. The 15 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
