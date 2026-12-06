# Fully faithful restriction of scalars along a locally surjective map

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsFullyFaithful`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : 𝒪 → 𝒪′ be a locally surjective map of sheaves of rings on a site. Then `Stacks.SheafOfModules.ChangeOfRings.fullyFaithfulOfIsLocallySurjective` makes restriction from 𝒪′-modules to 𝒪-modules fully faithful. An 𝒪-linear map between 𝒪′-module sheaves is 𝒪′-linear: scalars lift locally, and the sheaf condition on the target identifies morphisms agreeing locally. The definition applies Mathlib's presheaf Hom equivalence `PresheafOfModules.restrictHomEquivOfIsLocallySurjective` and uses extensionality to verify both inverse identities on morphisms.

The hypothesis is `Sheaf.IsLocallySurjective f`, not merely epimorphy in the category of ring sheaves. The site, ring and module universes are independent. The file cites [Stacks Project, Tag 0930](https://stacks.math.columbia.edu/tag/0930). The module docstring also lists faithfulness, fullness and a Hom bijection as separate results; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RestrictScalarsFullyFaithful.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 1 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.ChangeOfRings.faithful_restrictScalars`, `Stacks.SheafOfModules.ChangeOfRings.full_restrictScalars`, `Stacks.SheafOfModules.ChangeOfRings.homEquivOfIsLocallySurjective`, `Stacks.SheafOfModules.ChangeOfRings.restrictScalars_fullyFaithful_of_isLocallySurjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
