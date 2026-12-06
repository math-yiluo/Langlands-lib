# Changing the adjunction used to transpose a morphism

Module `StacksFrontier.CategoryTheory.Adjunction.TransposeConjugate`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given adjunctions `adj₁ : L₁ ⊣ R₁` and `adj₂ : L₂ ⊣ R₂` and `α : L₂ ⟶ L₁`, the conjugate of `α` is a transformation `R₁ ⟶ R₂`. `homEquiv_symm_conjugateEquiv`: for `g : X ⟶ R₁.obj Y`, `(adj₂.homEquiv X Y).symm (g ≫ (conjugateEquiv adj₁ adj₂ α).app Y) = α.app X ≫ (adj₁.homEquiv X Y).symm g`. It is `CategoryTheory.homEquiv_comp_conjugateEquiv` (from `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InternalHomMapLeftConjugate`) applied to the inverse transpose of `g` and read through the inverse hom-set bijections.

The module docstring also announces a corollary on invertibility of such transposes; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Adjunction/TransposeConjugate.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.isIso_homEquiv_symm_conjugateEquiv_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
