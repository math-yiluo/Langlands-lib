# Projective dimension by resolutions and Schanuel's lemma

Module `StacksFrontier.Algebra.Homology.ProjectiveDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Projective dimension

For an object X of an abelian category that admits a projective resolution, and d ≥ 0, `CategoryTheory.hasProjectiveDimensionLE_tfae_leftResolution` identifies four conditions: projective dimension at most d (Mathlib's `HasProjectiveDimensionLE`, defined by Ext vanishing), existence of a projective left resolution with terms zero above d, projectivity of the d-th syzygy in some such projective resolution without the length bound, and projectivity of that syzygy in every projective resolution. The syzygy is the degree-d cycles object of the augmented complex; in particular the zeroth syzygy is X. The proof shifts dimension along the short exact syzygy sequences with projective middle terms. A projective d-th syzygy gives the finite resolution by splicing the first d projective terms onto it.

The definition `leftResolutionOfProjectiveResolution` reads a Mathlib projective resolution as a left resolution for any object property satisfied by its terms. The lemmas in `StacksDraft.ProjectiveDimension` extract the augmentation `πZero`, which is epi and exact after the first differential, and compare exactness of a chain complex with that of its augmentation. The lemmas `exact_of_epi_comp` and `exact_of_comp_mono` preserve exactness of a pair after precomposing its first map with an epi or postcomposing its second map with a mono.

## Schanuel's lemma

Over a ring R, not necessarily commutative, from short exact sequences 0 → K → P₁ → M → 0 and 0 → L → P₂ → M → 0 with P₁ and P₂ projective, `schanuel` gives isomorphisms K ⊕ P₂ ≅ P₁ ⊕ L and P₁ ⊕ P₂ ≅ P₁ ⊕ P₂. They form an isomorphism of the short exact sequences obtained by adjoining the identity of P₂ and of P₁ respectively, over the identity of M. Projectivity lifts each quotient map through the other. These lifts give the middle isomorphism as a composite of two shears; `schanuel_phi_of_psi` transports it to the kernels. Exactness of the two rows, which needs no projectivity, is recorded by `schanuel_topRow_exact` and `schanuel_botRow_exact`; it rests on `exact_prodMap_id_coprod_zero` and `exact_id_prodMap_zero_coprod`, by which an exact pair c, p of linear maps stays exact after adjoining an identity factor, as c × id followed by (p, 0) and as id × c followed by (0, p).

The docstrings of the file also describe a module of infinite projective dimension over the dual numbers, the projectivity of the last syzygy of a truncated resolution, and localization of bounds on projective and global dimension; none of these is declared in the file. No declaration here carries Tag 065S, which a docstring attributes to Mathlib's dimension-shifting lemmas.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0CXC](https://stacks.math.columbia.edu/tag/0CXC) | `CategoryTheory.hasProjectiveDimensionLE_tfae_leftResolution` | A resolution `⋯ → P₁ → P₀ → M → 0` is an `ObjectProperty.LeftResolution` by the class of projective objects (00LQ), the notion 00O7 uses; the source's `M`, `Ker(P₀ → M)` and `Ker(P_{d-1} → P_{d-2})` are the single syzygy `(F.complex.toSingle₀AsComplex X F.π).cycles d`, the `d`-th cycles of the augmentation `F.π` read as a complex; see the module docstring. |
| [00O3](https://stacks.math.columbia.edu/tag/00O3) | `schanuel` |  |
| [065S](https://stacks.math.columbia.edu/tag/065S) | `CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLT_X₁` | (1) |
| [065S](https://stacks.math.columbia.edu/tag/065S) | `CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLT_X₂` | (2) |
| [065S](https://stacks.math.columbia.edu/tag/065S) | `CategoryTheory.ShortComplex.ShortExact.hasProjectiveDimensionLT_X₃` | (3) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 17.2.1 | `projective_cycles_iff` | more general |
| EGA | 0 17.2.1 | `exists_projectiveResolution_isZero` | partial |
| EGA | 0 17.2.1 | `CategoryTheory.hasProjectiveDimensionLE_tfae_leftResolution` | dim.proj resolution char |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/ProjectiveDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 66 declarations of the source file 44 are kept. The 22 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 7 others belong to declarations left out.
