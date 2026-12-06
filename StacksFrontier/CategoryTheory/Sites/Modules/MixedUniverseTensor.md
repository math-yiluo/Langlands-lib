# Restriction of pure tensors in mixed universes

Module `StacksFrontier.CategoryTheory.Sites.Modules.MixedUniverseTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`PresheafOfModules.MixedTensor.tensorObj_map_tmul`: for a presheaf of commutative rings `R` and presheaves of `R`-modules `M₁` and `M₂` with sections in independent universes `m` and `n`, the restriction map of the objectwise tensor product `PresheafOfModules.tensorObj M₁ M₂` along `f : X ⟶ Y` sends a pure tensor `x ⊗ₜ y` to `M₁.restrictₛₗ f x ⊗ₜ M₂.restrictₛₗ f y`. It holds by `rfl` and is a `simp` lemma.

The module docstring announces mixed-universe tensor products of modules, universe lifts of presheaves of modules and comparisons with the monoidal tensor product; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Modules/MixedUniverseTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 1 are kept. The 27 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
