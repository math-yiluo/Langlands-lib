# Functorial monomorphisms into injective objects

Module `StacksFrontier.CategoryTheory.Preadditive.Injective.GrothendieckFunctorial`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a Grothendieck abelian category `C`, apply Mathlib's functorial factorization of a morphism as a monomorphism followed by a map with the right lifting property against monomorphisms (`factorizationData`) to each zero map `X ⟶ 0` (the functor `zeroArrowFunctor : C ⥤ Arrow C`). The middle objects form an endofunctor `embedding C` whose values are injective (`injective_embedding_obj`, by a Mathlib instance for this factorization). This is the functorial injective embedding of Stacks, Tag 0139, as the file cites it. The first maps in the factorizations give a natural transformation `unit : 𝟭 C ⟶ embedding C` with monomorphic components (`mono_unit_app`).

The module docstring also announces the packaging of these data as functorial injective embeddings; that is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Preadditive/Injective/GrothendieckFunctorial.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 6 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Injectives.FunctorialEmbedding.hasFunctorialInjectiveEmbeddings`, `Stacks.Injectives.FunctorialEmbedding.injectiveEmbedding`, `Stacks.Injectives.FunctorialEmbedding.injectiveEmbeddingUnit`, `Stacks.Injectives.FunctorialEmbedding.mono_injectiveEmbeddingUnit_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
