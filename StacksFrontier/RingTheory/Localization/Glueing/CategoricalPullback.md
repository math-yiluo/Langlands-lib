# Composition of extension of scalars

Module `StacksFrontier.RingTheory.Localization.Glueing.CategoricalPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For maps of commutative rings f : R₁ → R₂ and g : R₂ → R₃, in independent universes, `ModuleGlueing.extendScalarsComp` identifies extension of scalars along g∘f with extension along f followed by extension along g, on modules in the universe `max u u₂ u₃`. The isomorphism is obtained from the extension–restriction adjunctions and the composition isomorphism for restriction of scalars. `homEquiv_extendScalarsComp`: under the adjunction for g∘f, its component corresponds to the composite of the two units with the restriction identification. `extendScalarsComp_hom_app_one_tmul`: it sends 1 ⊗ m to 1 ⊗ (1 ⊗ m).

The module docstring also announces a functor from modules into a categorical pullback of module categories, which the file does not hold.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Localization/Glueing/CategoricalPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 3 are kept. The 1 left out are not needed by the results for which the extract is made: `ModuleGlueing.extensionOfScalarsToPullback`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
