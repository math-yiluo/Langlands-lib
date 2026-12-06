# Cohomology of Hom complexes and derived morphisms

Module `StacksFrontier.Homology.HomComplex.RHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file identifies degree-n cohomology of the Hom complex of ℤ-indexed cochain complexes with morphisms into the shifted target, first in the homotopy category and then, under an adaptedness hypothesis, in the derived category.

- `homComplexHomologyAddEquiv` (Stacks 0A5X): for complexes `L`, `M` in any preadditive category, an additive equivalence Hⁿ(Hom•(L, M)) ≃+ Hom_{K(C)}(L, M⟦n⟧).
- `cohomologyClassPrecomp` and `cohomologyClassPostcomp` are the maps on cohomology classes induced by a map in the first and in the second variable, built from cocycles (`cocyclePrecompAddMonoidHom`, `cocyclePostcompAddMonoidHom`). Under `CohomologyClass.toHom` they become precomposition with the map and postcomposition with its shift in the homotopy category (`toHom_cohomologyClassPrecomp`, `toHom_cohomologyClassPostcomp`).
- For abelian C with a derived category, `qhMapAddEquivOfBijective` makes a bijective map `DerivedCategory.Qh.map` an additive equivalence. With it, `cohomologyClassRHomAddEquivOfIsKInjective` identifies the cohomology classes of Hom•(L, I) with Hom_{D(C)}(L, I⟦n⟧) when I is K-injective.
- For a ring `R` (not necessarily commutative) and a complex `P` of projective `R`-modules with `P.IsStrictlyLE d`, `cohomologyClassRHomAddEquiv` (Stacks 0A66) identifies the cohomology classes of Hom•(P, L) with Hom_{D(R)}(P, L⟦n⟧) for every complex `L`, and `homComplexHomologyRHomAddEquiv` states the same on homology.

Each equivalence sends a class to the image under `DerivedCategory.Qh` of the morphism it represents; bijectivity comes from `Qh` being bijective on morphisms into a K-injective complex or out of a K-projective one, and `P` is K-projective by `isKProjective_of_projective`.

## Watch for

- These are degreewise isomorphisms of abelian groups, not a comparison of derived internal Hom objects; the Hom complex is Mathlib's abelian-group-valued `HomComplex`.
- The module docstring also announces naturality of the projective-source comparison, its compatibility with the K-injective comparison, and bijectivity corollaries; these are not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A5X](https://stacks.math.columbia.edu/tag/0A5X) | `homComplexHomologyAddEquiv` |  |
| [0A66](https://stacks.math.columbia.edu/tag/0A66) | `cohomologyClassRHomAddEquiv` |  |
| [0A66](https://stacks.math.columbia.edu/tag/0A66) | `homComplexHomologyRHomAddEquiv` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/HomComplex/RHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 19 are kept. The 7 left out are not needed by the results for which the extract is made: `cohomologyClassRHomAddEquiv_naturality_left`, `cohomologyClassRHomAddEquiv_naturality_right`, `homComplexRHom_eq_isKInjective_model_route`, `homComplexRHom_isKInjective_model_comm`, `homComplex_of_isKInjective_represents_RHom`, `homComplex_represents_RHom`, `isIso_Qh_map_quotient_map_of_quasiIso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
