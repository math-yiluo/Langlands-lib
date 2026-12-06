# Page complexes of a filtered cochain complex

Module `StacksFrontier.Algebra.Homology.SpectralSequence.FilteredComplex.Basic.PageComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `K` be a cochain complex in an abelian category and let `F p n` be a family of subobjects of `Kⁿ`. With `n = p + q`, `FilteredComplexSpectralSequence.pageObj` is the subquotient `Z_r/(D_r ⊓ Z_r)` of `Kⁿ`. The differential of `K` carries cycles into cycles (`deltaCycles`) and denominators into denominators. Thus `pageMap` is induced by that differential, shifts bidegree by `(r, 1 - r)`, and squares to zero. These maps form `pageComplex`.

If the family decreases in `p`, `pageCyclesιIsKernel` identifies the kernel of the outgoing differential as the kernel numerator modulo `D_r ⊓ Z_r`. The proof lifts a map into the page along the quotient epimorphism, up to an epimorphic refinement, then checks that the lift lands in the kernel numerator. To compute the cokernel of the incoming differential into that kernel, enlarge the denominator by the image under the differential of `Z_r` in filtration degree `p - r` and total degree `n - 1`. `exists_pageTurn` identifies the resulting subquotient with the next page, giving the epimorphism `pageπ`; `wπ_aux` and `hπ_aux` show that `pageπ` kills, and is the cokernel of, a lift of the incoming differential. The assembly of the homology isomorphism is not in this file.

For the subobjects `Fᵖ Kⁿ` of a filtration by subcomplexes, with `Z` and `D` pinned to their formulas, the file shows that `F` decreases (`F_antitone`), that `Z_r = Fᵖ Kⁿ` for `r ≤ 0` (`Z_eq_F`) and `D₀ = F^(p+1) Kⁿ` (`D_zero_eq_F`), and computes `Z_r` and `D_r` when the relevant filtration steps are zero or the whole term (`Z_eq_bot`, `Z_eq_kernelSubobject_inf`, `D_eq_sup`). For a filtration finite in each degree, `exists_F_eq_top` and `exists_F_eq_bot` give the steps where `Fᵖ Kⁿ` is `⊤` and `⊥`. Given a spectral sequence with pages identified with the subquotients, `CochainComplex.Filtered.isZero_page` gives vanishing whenever `Z_r ≤ D_r`.

`prop_of_filtration`: a weak Serre class containing the graded pieces of a decreasing filtration of an object that is `⊤` at `a` and `⊥` at `b ≥ a` contains the object. `prop_homology_of_prop_gradedPiece`: if a decreasing family `V p` of subobjects of `Lⁿ` killed by `dⁿ` contains `Ker(dⁿ)` at `a` and is `⊥` at `b ≥ a`, and a weak Serre class contains every `V p/(V (p+1) ⊔ Im(dⁿ⁻¹) ⊓ V p)`, it contains `Hⁿ(L)`. `prop_page_of_le`: a weak Serre class containing every term of one page of a spectral sequence contains every term of each later page, by closure under homology. `CochainComplex.isIso_homologyMap_of_isIso_f`: a morphism of cochain complexes that is an isomorphism in degrees `n - 1`, `n` and `n + 1` induces an isomorphism on `Hⁿ`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/SpectralSequence/FilteredComplex/Basic/PageComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 74 declarations of the source file 73 are kept. The 1 left out are not needed by the results for which the extract is made: `FilteredComplexSpectralSequence.imageSubobject_deltaCycles`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
