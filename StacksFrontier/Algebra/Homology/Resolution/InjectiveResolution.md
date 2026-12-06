# Injective resolutions and factorization through quasi-isomorphisms

Module `StacksFrontier.Algebra.Homology.Resolution.InjectiveResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be abelian. With enough injectives, `CochainComplex.exists_injectiveResolution_isStrictlyGE` resolves an integer-indexed cochain complex `K` whose cohomology vanishes below `a`. The resolving complex is zero on terms below `a`. The same resolution map has monomorphic components if `K` itself is zero on terms below `a`. The proof applies the bounded-below resolution construction for an object property to the property of being injective, using the monomorphism into a chosen injective object.

## Factorization

For a quasi-isomorphism `α : K ⟶ L` and a K-injective complex `I`, `bijective_precomp_quotient_map` makes precomposition by `α` a bijection from maps `L ⟶ I` to maps `K ⟶ I` in the homotopy category. This follows from Mathlib's `IsKInjective.rightOrthogonal` (a K-injective complex is right orthogonal to the acyclic complexes), since the quasi-isomorphisms of the homotopy category are the morphisms whose cone is acyclic.

`IsKInjective.exists_factorization_of_quasiIso` therefore factors every `γ : K ⟶ I` as `α ≫ β` up to homotopy. If all terms of `I` are injective and every component of `α` is monic, it also gives a strict factorization. Extend the homotopy components across these monomorphisms by injectivity, then subtract the resulting null-homotopic map from the chosen `β`.

The module docstring also announces the criterion that the cohomology of `K` vanishes below `n` exactly when `K` is quasi-isomorphic to a complex zero below `n`, a separate statement of the uniqueness of the factorization up to homotopy (it follows from the injectivity in `bijective_precomp_quotient_map`) and short exact sequences of injective resolutions; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [013K](https://stacks.math.columbia.edu/tag/013K) | `exists_injectiveResolution_isStrictlyGE` |  |
| [05TF](https://stacks.math.columbia.edu/tag/05TF) | `bijective_precomp_quotient_map` |  |
| [013P](https://stacks.math.columbia.edu/tag/013P) | `IsKInjective.exists_factorization_of_quasiIso` | for a K-injective target, which by 013R covers the source's hypothesis that the target be bounded below with injective terms; the extra hypotheses of part (2) are attached to its own conjunct |
| [05TG](https://stacks.math.columbia.edu/tag/05TG) | `CochainComplex.IsKInjective.Qh_map_bijective` | the bijection `Mor_{K(A)}(K, I) → Mor_{D(A)}(K, I)` for a K-injective `I` |
| [05TG](https://stacks.math.columbia.edu/tag/05TG) | `CochainComplex.isKInjective_of_injective` | a complex strictly bounded below with injective terms is K-injective |
| [013R](https://stacks.math.columbia.edu/tag/013R) | `CochainComplex.isKInjective_of_injective` | the lemma's induction, with a supplied bound `d` for the boundedness below: a complex which is strictly bounded below by `d` and whose terms are injective objects is K-injective |
| [013R](https://stacks.math.columbia.edu/tag/013R) | `CochainComplex.IsKInjective.nonempty_homotopy_zero` | the conclusion at one morphism, the source's sentence: a morphism from an acyclic complex to a K-injective complex is homotopic to zero |
| [013R](https://stacks.math.columbia.edu/tag/013R) | `CochainComplex.IsKInjective.rightOrthogonal` | the conclusion in `K(A)`: a K-injective complex is right orthogonal to the acyclic complexes, i.e. every morphism `K ⟶ I` of `K(A)` with `K` acyclic is zero |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 3.2.3 | `exists_injectiveResolution_isStrictlyGE` | (4) existence |
| SGA | 4½ Etat_0 4.2.3.1 | `exists_injectiveResolution_isStrictlyGE` | Corollary 1 |
| SGA | 2 VIII 1.4 | `IsKInjective.exists_factorization_of_quasiIso` | existence of Cu |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/Resolution/InjectiveResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 5 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
