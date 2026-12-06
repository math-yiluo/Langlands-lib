# The skyscraper sheaf of modules at a point

Module `StacksFrontier.Topology.Sheaves.Modules.Skyscraper`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a sheaf of rings on a topological space X and x ∈ X. The file constructs the skyscraper functor i_{x,*} from modules over the stalk ring Oₓ to sheaves of O-modules, proves that it is exact, and that its stalk at x returns the module.

## Main definitions and results

- `skyscraperAb O x M`: for an Oₓ-module M, the presheaf of abelian groups whose sections over U are the functions from the proposition x ∈ U to M, that is M if x ∈ U and zero otherwise; restriction is precomposition with x ∈ V → x ∈ U. `skyscraperModule` lets O(U) act through the germ at x (`skyscraperGerm`), and `skyscraperVal` is the resulting presheaf of O-modules.
- `isSheaf_skyscraperAb`: it is a sheaf. A cover of an open containing x has a member containing x, which gives the gluing, and a section over such an open is determined by its value. `skyscraperObj O x M` is the sheaf of O-modules, `skyscraperMap` the morphism induced by a linear map, and `skyscraperFunctor O x` the functor.
- `skyscraperStalkIso`: a natural isomorphism i_{x,*} followed by `stalkFunctor O x` ≅ identity. It inverts `toSkyscraperStalk`, which sends m to the germ at x of the constant section m and is injective and surjective (`toSkyscraperStalk_injective`, `toSkyscraperStalk_surjective`), giving `skyscraperStalkEquiv` and `skyscraperStalkIsoObj`.
- `skyscraperEvalIso` and `isZero_skyscraperEval`: sections over U, as a functor of M (`skyscraperEval`), are restriction of scalars along the germ map O(U) → Oₓ if x ∈ U, and zero otherwise. Hence they preserve finite limits and colimits (`skyscraperEval_preservesFiniteLimits`, `skyscraperEval_preservesFiniteColimits`).
- `skyscraperFunctor_preservesFiniteLimits` and `skyscraperFunctor_preservesFiniteColimits`: i_{x,*} is exact. Finite limits and colimits of presheaves of modules are detected open by open, so i_{x,*} followed by the inclusion into presheaves of modules preserves them (`skyscraperForget_preservesFiniteLimits`, `skyscraperForget_preservesFiniteColimits`), and that fully faithful inclusion reflects them. `skyscraperFunctor_additive` gives additivity.

## Watch for

Writing the sections as functions out of the proposition x ∈ U avoids a case distinction: the restriction maps satisfy the presheaf axioms by proof irrelevance, and the value at an open not containing x is a subsingleton by definition. The module structure `skyscraperModule` is only a local instance. Everything lies in one universe u.

The module docstring cites Tags 009A and 06YB.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/Skyscraper.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
