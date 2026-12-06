# Pointwise ranges and factorization through a monomorphism

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.WellPowered`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a presheaf of rings on a category, and `f : M₁ ⟶ M₂` a morphism of presheaves of `R`-modules. The submodule presheaf `PresheafOfModules.Submodule.range f` has as value at each object X the range of the component of f at X. Naturality makes the pointwise ranges compatible with restriction. The range of a submodule inclusion recovers that submodule (`PresheafOfModules.Submodule.range_ι`), and the range of a composite lies in the range of the second map (`PresheafOfModules.Submodule.range_comp_le`).

Given `f : M₁ ⟶ M` and a monomorphism `g : M₂ ⟶ M` with `range f ≤ range g`, `PresheafOfModules.factorThru` gives a morphism `M₁ ⟶ M₂` whose composite with `g` is `f` (`PresheafOfModules.factorThru_comp`). The components are obtained by inverting each injective component of g onto its range. Composing with `g` and using pointwise injectivity proves compatibility with restriction.

The object, morphism, ring and module universes are independent. The module docstring also announces the identification of subobjects with submodule presheaves and well-poweredness; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/WellPowered.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 10 are kept. The 5 left out are not needed by the results for which the extract is made: `PresheafOfModules.Submodule.range_isIso_comp`, `PresheafOfModules.Submodule.range_mk_arrow`, `PresheafOfModules.mk_le_mk_iff_range_le`, `PresheafOfModules.subobjectSubmodule`, `PresheafOfModules.wellPowered'`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
