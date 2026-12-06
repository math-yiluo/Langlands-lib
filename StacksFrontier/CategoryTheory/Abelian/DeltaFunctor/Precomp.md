# Precomposition of a cohomological delta functor

Module `StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.Precomp`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cohomological δ-functor `F` from `A` to `B` (abelian categories) and an additive functor `Ψ : A' ⥤ A` preserving finite limits and finite colimits, `precomp` is a cohomological δ-functor on `A'` with degree-`n` functor `Ψ ⋙ Fⁿ` (`precomp_functor`). Its connecting map at a short exact sequence `S` is that of `F` at the short exact sequence `Ψ(S)` (`precomp_δ`). Every axiom is the corresponding axiom of `F` at `Ψ(S)`; naturality uses `mapShortComplexHom`, the image of a morphism of short complexes under `Ψ`.

The module docstring also announces morphisms of precomposed δ-functors and an effaceability criterion for them; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Abelian/DeltaFunctor/Precomp.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 7 are kept. The 5 left out are not needed by the results for which the extract is made: `CategoryTheory.DeltaFunctor.Effaceable.precomp`, `CategoryTheory.DeltaFunctor.precompHom`, `CategoryTheory.DeltaFunctor.precompHom_app`, `CategoryTheory.DeltaFunctor.precompNatTrans`, `CategoryTheory.DeltaFunctor.precompNatTrans_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
