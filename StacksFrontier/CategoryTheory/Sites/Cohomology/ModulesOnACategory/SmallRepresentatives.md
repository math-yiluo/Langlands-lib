# Small quasi-isomorphic subcomplexes on a chaotic site

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.SmallRepresentatives`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a sheaf of rings on a category C with the chaotic topology ⊥, with sheafification for abelian groups, `WEqualsLocallyBijective` and a derived category D(R) of sheaves of R-modules assumed. `derivedObjectSize R K` is the size of K ∈ D(R): the infimum of the section sizes `complexSectionSize F` of the complexes F with Q(F) ≅ K. `chaoticSheafPresheafEquivalence` identifies sheaves of R-modules with presheaves of modules over R for the chaotic topology.

`exists_small_quasiIso_subcomplex` (Tag 0GYY): there is a cardinal κ, depending only on C and R, such that every complex F with Q(F) ≅ K admits a monomorphism H ⟶ F that is a quasi-isomorphism with `complexSectionSize H ≤ max κ (derivedObjectSize R K)`.

The proof takes κ = max(κ₀, ℵ₀), with κ₀ the bound for subcomplexes containing given sections from `SmallSubcomplexesOfSections`. A least-size representative G of K supplies the bound for choosing cycles in F covering every cohomology section. Successive enlargements add preimages for boundaries present at earlier stages. Countable iteration preserves the bound, and the union of the stages is a sectionwise supremum, a sheaf because the topology is chaotic. The cycle coverage gives surjectivity on cohomology and the boundary preimages give injectivity. The chaotic topology allows these checks on sections.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0GYY](https://stacks.math.columbia.edu/tag/0GYY) | `exists_small_quasiIso_subcomplex` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/ModulesOnACategory/SmallRepresentatives.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
