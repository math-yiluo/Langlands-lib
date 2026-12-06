# The sheafification unit on a module presheaf that is already a sheaf

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafifyUnitIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `α : R₀ ⟶ R` be a locally bijective map from a ring presheaf to a ring sheaf on `(C,J)`, and assume weak sheafification of abelian-group presheaves in the common ring and module universe, inverting exactly the locally bijective maps.

If the underlying abelian-group presheaf of the `R₀`-module presheaf `M` is a sheaf, `PresheafOfModules.isIso_toPresheaf_map_unit_app` shows that the module sheafification unit is an isomorphism after forgetting module structure: it becomes the ordinary sheafification unit of the underlying sheaf. The theorem `bijective_unit_app_app_of_isSheaf` gives bijectivity on each object's sections. The map `unitAppEquiv` bundles the resulting linear equivalence over the original section ring, with the target restricted along `α`; `unitAppEquiv_apply` identifies it with the unit on sections.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SheafifyUnitIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
