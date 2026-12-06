# Extension of scalars for presheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Presheaf.PullbackModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a natural transformation `α : R → R'` of presheaves of commutative rings on `C`, `Stacks.PullbackModel.extendScalars` sends a presheaf of `R`-modules `M` to the presheaf with sections `R'(U) ⊗_{R(U)} M(U)`. On each restriction, `extendScalarsObj_map_tmul` sends a pure tensor to the tensor of its restrictions. The semilinear base-change map `Stacks.PullbackModel.baseChange` sends `b ⊗ m` to `σ(b) ⊗ φ(m)` for a commuting square of commutative rings and a semilinear map `φ` over the lower-ring map. The commuting square gives the balancing identity.

`Stacks.PullbackModel.extendScalarsAdjunction` makes this functor left adjoint to restriction of scalars along `α`. The module-level adjunctions assemble into a presheaf adjunction by checking compatibility with restrictions on generators `1 ⊗ m`; `transposeApp_tmul` computes the inverse transpose on those generators. The rings and the module sections are in the same universe, independently of the category universes.

Separately, `Stacks.PullbackModel.representablyFlat_opensMap` makes inverse image on opens for a continuous map representably flat. For an open `U` of the source, the opens `V` of the target satisfying `U ⊆ f⁻¹V` contain the top open and are closed under pairwise intersections; their poset is cofiltered.

The module docstring also announces the identification of this extension of scalars with Mathlib's `PresheafOfModules.pullback` and the filteredness of the index category for `Opens.map f`; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Presheaf/PullbackModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 20 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
