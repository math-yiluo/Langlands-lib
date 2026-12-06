# The direct-sum formula for extension from a slice

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.SliceExtensionFormula`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `O` be a presheaf of rings on a category `C`, `U` an object, and `G` a presheaf of modules over the restriction of `O` to `C/U`. At `V`, `Stacks.Sites.OverModules.extensionFormula` is the direct sum of `G(V → U)` over all arrows `φ : V ⟶ U`. For `f : V ⟶ W`, `extensionFormulaMap` takes the summand at `ψ : W ⟶ U` to that at `ψ ∘ f`, applying the restriction of `G` along the corresponding arrow of the slice.

`extensionFormulaObject` makes these direct sums a presheaf of `O`-modules. The identity, composition and semilinearity laws are checked on single summands using the restriction laws of `G`. The map `extensionFormulaInclusion` from `G` to the restriction of this presheaf uses, at each `φ : V ⟶ U`, the inclusion of the corresponding summand.

No topology or commutativity assumption is needed. The modules of `G` lie in universe `max v m`, with `v` the morphism universe of `C` and `m` free. The module docstring also announces the identification of these direct sums with the sections of the extension `j_{U!} G`; it is not in this file, which proves no adjunction.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/SliceExtensionFormula.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 10 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.Sites.OverModules.extensionFormulaCoprodEquiv`, `Stacks.Sites.OverModules.extensionFormulaCoprodEquiv_map`, `Stacks.Sites.OverModules.extensionFormulaCoprodEquiv_ι`, `Stacks.Sites.OverModules.extensionFormulaCoprodRestriction`, `Stacks.Sites.OverModules.extensionFormulaCoprodRestriction_eq`, `Stacks.Sites.OverModules.extensionObjLinearEquivDirectSum`, `Stacks.Sites.OverModules.extensionPresheafIsoFormulaObject`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
