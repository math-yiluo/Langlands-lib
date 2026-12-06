# Sections and monomorphisms for extension by zero

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.Localization.RestrictionPreservesInjectivesEssentiallySmall`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let C be an essentially `u`-small site whose morphisms, sheaf of rings `R` and modules lie in the universe `u`, its objects in any universe, and let U be an object. For a sheaf G of modules on the slice C/U, the presheaf on C whose sheafification is the extension by zero of G has sections at V given by the direct sum of G evaluated at arrows V→U. The identification `extensionByZeroPresheafSectionIso` is compatible with the summand injections and with maps of module sheaves. The slice remains essentially `u`-small (`essentiallySmall_over`), so restriction along `Over.forget U` is a right adjoint, on presheaves of modules (`presheafRestrictionIsRightAdjoint`, `presheafRestrictionSheafIsRightAdjoint`) and, given weak sheafification and the local-bijection condition, on sheaves of modules (`sheafRestrictionIsRightAdjoint`).

The direct sum sends a family of monomorphisms of the component modules to a monomorphism (`extensionByZeroSummandsMap_mono`, by AB4 for modules); by naturality of the identification the presheaf construction preserves monomorphisms, and sheafification, left exact once `hasSheafifyEssentiallySmallSite` supplies `HasSheafify`, passes this to extension by zero. This proves `extensionByZero_preservesMonomorphisms`. The module docstring announces that restriction to C/U preserves injective objects, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/Localization/RestrictionPreservesInjectivesEssentiallySmall.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 12 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.Localization.injective_over_of_essentiallySmall`, `Stacks.Cohomology.Localization.preservesInjectiveObjects_overFunctor_of_essentiallySmall`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
