# Additivity of restriction of module sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.OverFiniteFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a continuous functor G : (C,J) → (D,K), sheaves of rings S and R on the respective sites in the same universe, and a ring map S → G_*R, restriction of module sheaves along G with this change of scalars is additive (`SheafOfModules.instAdditivePushforward`). On a morphism it reindexes its component maps and restricts scalars, operations that preserve addition definitionally.

The instances `SheafOfModules.instAdditiveOverFunctor` and `SheafOfModules.instAdditiveOverMap` state additivity of restriction to a slice and of restriction from the slice over Y to the slice over X along X → Y. These do not require pullbacks or sheafification. All three instances take the modules in the universe `w` of the rings. The finite local freeness criterion discussed in the module docstring is not proved here; see [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL) for the definitions.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/OverFiniteFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.exists_cover_isColimitCofan_of_coversTop`, `Stacks.SheafOfModules.exists_isColimitCofan_over_of_le`, `Stacks.SheafOfModules.isColimitCofanOver`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
