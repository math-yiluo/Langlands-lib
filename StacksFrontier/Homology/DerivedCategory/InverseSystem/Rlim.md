# The right derived inverse limit of a countable tower

Module `StacksFrontier.Homology.DerivedCategory.InverseSystem.Rlim`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For inverse systems of abelian groups indexed by ℕ (`Rlim.InvSystemAb`, functors `ℕᵒᵖ ⥤ Ab`), the inverse-limit functor has a right derived functor on the unbounded derived categories. Throughout, `Rlim.delta A` is the difference `1 - shift` on the product `∏ₙ Aₙ`.

## Main results

`lim_hasRightDerivedFunctor_and_computations` (Tag 07KW) gives a functor `RF : D(InvSystemAb) ⥤ D(Ab)` with a natural transformation `α` making it a right derived functor of `lim` with respect to quasi-isomorphisms, such that:

- for A in degree zero, the cohomology of `RF(A)` vanishes in degrees p > 1, and `RF(A)` is isomorphic to the image of a complex concentrated in degrees 0 and 1 with both terms the product and differential `Rlim.delta A`;
- `H¹(RF(A))` vanishes for a Mittag-Leffler system, and is isomorphic to the cokernel of `Rlim.delta A`, also for every other right derived functor `RF'` of `lim`; the limit is the kernel, and when `H¹` vanishes, `0 → lim A → ∏ → ∏ → 0` is short exact;
- every complex of systems is quasi-isomorphic to one whose terms have vanishing `H¹`, and on such a complex `RF` is computed by the termwise limit complex;
- `RF` commutes with shifts compatibly with `α`, is triangulated, and `lim ≅ H⁰ ∘ RF ∘ (single in degree 0)`.

`firstDerivedLimit_iso_cokernel_of_isRightDerivedFunctor` extracts the cokernel statement: for any right derived functor `RF` of `lim`, `H¹(RF(A))` is isomorphic to `Rlim.firstDerivedLimit A`.

Also public: `prefixProductTower G k`, whose stage n is the product of `G i` for i < n + k, with surjective restriction maps, hence Mittag-Leffler; the embedding `toPrefixProductTower A` of A into `prefixProductTower (fun n ↦ Aₙ) 1`, giving `exists_mono_mittagLeffler`; `mittagLeffler_shortExact_map_lim`, that for a short exact sequence with first two terms Mittag-Leffler the third is Mittag-Leffler and `lim` keeps it short exact; and the product functor `productFunctor` with `prodMap`, `limitToProdNatTrans` and their compatibilities with shift and difference.

## Proof

The last two facts make Mittag-Leffler systems an adapted class, which gives the derived functor on the bounded below derived category. The two-step resolution of A by prefix-product towers, with difference map between them, shows that it is represented by the two-term product complex, so its cohomology vanishes in degree two; this vanishing gives the extension to the unbounded derived category, with acyclic replacements, triangulation and the termwise computation. Vanishing of `H¹` is shown equivalent to surjectivity of `Rlim.delta A` and to right acyclicity.

## Watch for

The module docstring also announces a bare existence statement, the six-term exact sequence of `lim` and `R¹lim`, and the comparison of degree-zero cohomology with the limit for systems of complexes; none of these is in the file. The `HasDerivedCategory` instances used are local.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07KW](https://stacks.math.columbia.edu/tag/07KW) | `lim_hasRightDerivedFunctor_and_computations` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/InverseSystem/Rlim.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 151 declarations of the source file 97 are kept. The 54 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
