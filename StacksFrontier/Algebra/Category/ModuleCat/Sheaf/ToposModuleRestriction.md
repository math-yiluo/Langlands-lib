# Inverse image of sheaves of modules along a continuous functor is restriction

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposModuleRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `G : C ⥤ D` be a continuous functor of sites and `O` a sheaf of rings on `D`. The natural isomorphism `Stacks.Sheaves.ToposPullback.restrictionModuleIso` identifies the inverse image of module sheaves along the set-sheaf restriction functor with `restrictionModules`, after restricting scalars along `restrictionRingIso`. Here `restrictionModules` is the pushforward of module sheaves along `G` with the identity structure map; its values are modules over the restricted ring sheaf, which `restrictionRingIso` identifies with the inverse-image ring sheaf.

Over an object `X`, the sections on both sides are those of the original module over `G X`. Comparing the transported addition and scalar action with the original ones gives mutually inverse linear identity maps (`restrictionModuleHom`, `restrictionModuleHomInv`). The resulting `restrictionModuleObjIso` assembles into `restrictionModuleSheafIso` and is natural in the module. Both sites have sections in the same universe, and forgetting rings and abelian groups to sets preserves the sheaf condition on each. The module docstring also lists a lemma identifying restriction followed by restriction of scalars with a pushforward; it is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ToposModuleRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.ToposPullback.restrictionModules_comp_restrictScalars`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
