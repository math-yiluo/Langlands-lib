# Compatibility of first-variable internal Hom with currying

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomMapLeftConjugate`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given adjunctions `L₁ ⊣ R₁` and `L₂ ⊣ R₂` and a natural transformation `α : L₂ ⟶ L₁`, `CategoryTheory.homEquiv_comp_conjugateEquiv` says that transposing a map out of `L₁(c)` and then composing with the mate of `α` agrees with transposing its precomposition by `α_c`. This follows from the unit formula for transposition and naturality. Conversely, `CategoryTheory.conjugateEquiv_eq_of_homEquiv` determines the mate by that identity, using the counit as a test morphism.

For sheaves of modules over a sheaf of commutative rings `R`, with weak abelian-group sheafification and locally bijective weak equivalences, `Stacks.SheafOfModules.InternalHom.homEquiv_comp_sheafInternalHomMapLeft` gives the compatibility explicitly: for `k : F' ⟶ F`, precomposing the transpose of `F ⊗ G ⟶ H` by `k` in the internal-Hom source agrees with transposing the composite `F' ⊗ G ⟶ F ⊗ G ⟶ H`. The proof computes on underlying presheaves, where the currying bijection is described by `tensorLeftAdjunction_homEquiv_val`, using the tensor–sheafification comparison, naturality of the braiding (`whiskerLeft_comp_tensoringRightIsoTensorLeft`) and the presheaf identity `Stacks.PresheafOfModules.InternalHom.curryGlobal_comp_internalHomMapLeft`. The maps in the first variable assemble to `internalHomMapLeftNatTrans`, a natural transformation `Hom_R(F, −) ⟶ Hom_R(F', −)`. The ring and module universes are `max u v` for the object and morphism universes of the site.

The module docstring announces the identification of the conjugate of whiskering by `k` with `internalHomMapLeftNatTrans`; that statement is not in this file, which has only the two identities above it rests on.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/InternalHomMapLeftConjugate.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.InternalHom.conjugateEquiv_tensoringLeft_map`, `Stacks.SheafOfModules.InternalHom.conjugateEquiv_tensoringLeft_map_app`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
