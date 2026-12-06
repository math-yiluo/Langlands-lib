# Positive-degree abelian-sheaf cohomology classes vanish locally

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.HigherDirectImage.CohomologyPresheafLocallyZero`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C` be a small site with topology `J` and `[HasSheafify J AddCommGrpCat]`. For a sheaf of abelian groups `G`, `n > 0` and a class `ξ ∈ Hⁿ(U, G) = (G.cohomologyPresheaf n).obj (op U)`, `cohomologyPresheaf_locally_zero` gives a covering `S : J.Cover U` with `(G.cohomologyPresheaf n).map g.f.op ξ = 0` for every member `g`. The same statement for `Extⁿ(L U, G)`, where `L U = freeYonedaSheaf U` is the sheafified free abelian presheaf on `yoneda.obj U`, is `ext_generator_locally_zero`; the first is the second read through the definition of `cohomologyPresheaf`. The file also defines `cohomology R F n U` for a sheaf of `R`-modules `F` as the cohomology presheaf of its underlying abelian sheaf, evaluated at `U`.

The core is `injectiveResolution_homology_presheaf_locally_zero` (over any site, in universe `max u v`): for an injective resolution `I` of `G`, the presheaf `Hⁿ(I^•(-))` of the section complex (`sectionComplex`) is locally zero for `n > 0`. Its sheafification is the homology of the exact complex `I^•` in degree `n`, hence zero, and local injectivity of the unit of sheafification makes a section with zero image vanish on a covering.

The file then builds an additive isomorphism `extEquivSectionHomology : Extⁿ(L V, G) ≃+ Hⁿ(I^•(V))`, through the Hom complex `Hom(L V, I^•)` (`extEquivHomComplexHomology`, `homComplexHomologyEquivSectionHomology`, with the corepresentability isomorphism `eFun`), and proves it natural for precomposition with `L g` (`extEquivSectionHomology_naturality`). Transporting along it and using injectivity gives `ext_generator_locally_zero`.

The instance `enoughInjectives_sheaf` gives enough injectives in `Sheaf J AddCommGrpCat` for a small site.

The module docstring also announces a main theorem for the cohomology of sheaves of modules that is not in the file; only `cohomology` is defined for them.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 I 7.13 | `enoughInjectives_sheaf` | special case |
| SGA | 4 V 0.1.1 | `enoughInjectives_sheaf` | special case |
| SGA | 4 V 0.2.1 | `enoughInjectives_sheaf` | special case |
| SGA | 4 V 2.5.2 | `enoughInjectives_sheaf` | special case |
| SGA | 4½ Arcata 1.6.3 | `enoughInjectives_sheaf` | special case |
| SGA | 7 VII 1.4 | `freeYonedaSheaf` | special case |
| SGA | 4 V 3.1 | `injectiveResolution_homology_presheaf_locally_zero` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/HigherDirectImage/CohomologyPresheafLocallyZero.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 61 declarations of the source file 58 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.Locality.locality_of_cohomology`, `Stacks.Cohomology.Locality.restriction`, `Stacks.Cohomology.Locality.restriction_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 7 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
