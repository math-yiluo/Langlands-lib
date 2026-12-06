# Naturality and middle dinaturality of internal-Hom composition

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.CompositionFunctoriality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`compositionMap_natural` compares the internal-Hom composition map for `K`, `L`, `M` under maps `k : K' ⟶ K`, `l : L ⟶ L'`, and `m : M ⟶ M'`. The middle map is inserted in one or the other Hom factor, and the outer maps act contravariantly on `K` and covariantly on `M`. `compositionSection_homMap` verifies the identity on homogeneous local sections by associativity of composing their maps.

`compositionMap_natural_target` specializes to change of `M`, using `tensorTotalMap_id` (the total tensor of two identities is the identity); `compositionMap_dinatural_middle` specializes to `l : L ⟶ L'` with `K`, `M` fixed. In the latter the domain uses `SheafHom(L', M)` and `SheafHom(K, L)`, and the two paths insert the map into different factors.

The module docstring also announces the specialization to a change of `K`, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/CompositionFunctoriality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.compositionMap_natural_source`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
