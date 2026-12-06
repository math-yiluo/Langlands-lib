# Right derivation of an exact functor on bounded-below complexes

Module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.BaseChangeCondition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive exact functor `F : C ⥤ D` (preserving finite limits and finite colimits) of abelian categories with derived categories and enough injectives in C, `exactMapDerivedCategoryPlusIso` identifies its degreewise action on `D⁺(C)` with its total right derived functor there. Both factor through localization of the bounded-below homotopy category, because exactness preserves quasi-isomorphisms and makes the derived unit invertible there.

`exactRightDerivedPlusHomologyIso` gives the natural isomorphism `H^n(RF(K)) ≅ F(H^n(K))` for n ∈ ℤ, by transport of the degreewise homology comparison of the unbounded derived categories.

The base-change map on higher direct images and the condition BC(f, n, q₀) of Tag 0F02 that the module docstring announces are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/EtaleCohomology/BaseChangeHigher/BaseChangeCondition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 2 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
