# Transport of cohomological δ-functors

Module `StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.Transport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given a cohomological δ-functor `D` between preadditive categories and natural isomorphisms `e n : Dⁿ ≅ Gⁿ`, `ofIso` makes the family `G` a δ-functor (`ofIso_functor`). Its connecting map is the conjugate `(e n)⁻¹ ≫ δ_D ≫ e (n + 1)` (`ofIso_δ`). The exactness axioms are transferred across isomorphisms of short complexes.

`ofIsoHom` (components `(e n)⁻¹`) and `ofIsoInv` (components `e n`) are morphisms of δ-functors in both directions, and `ofIsoIso : D.ofIso G e ≅ D` assembles them. `IsUniversal.of_iso` transfers universality along any isomorphism of δ-functors, and `ofIso_isUniversal` applies it to the transport of a universal `D`.

The module docstring also announces a variant with the degree-zero isomorphism given separately and a universality criterion through right derived functors; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Abelian/DeltaFunctor/Transport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 12 are kept. The 10 left out are not needed by the results for which the extract is made: `CategoryTheory.DeltaFunctor.isUniversal_of_functor_iso_rightDerived`, `CategoryTheory.DeltaFunctor.isoFamilyOfSucc`, `CategoryTheory.DeltaFunctor.isoFamilyOfSucc_succ`, `CategoryTheory.DeltaFunctor.isoFamilyOfSucc_zero`, `CategoryTheory.DeltaFunctor.ofIsoSucc`, `CategoryTheory.DeltaFunctor.ofIsoSuccIso`, `CategoryTheory.DeltaFunctor.ofIsoSucc_functor`, `CategoryTheory.DeltaFunctor.ofIsoSucc_isUniversal`, `CategoryTheory.DeltaFunctor.ofIsoSucc_δ_succ`, `CategoryTheory.DeltaFunctor.ofIsoSucc_δ_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
