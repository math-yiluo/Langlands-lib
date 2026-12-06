# Removing a reflexive object transport from a composite

Module `StacksFrontier.CategoryTheory.EqToHomAbsorption`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a proof h : X = X in a category, the morphism `eqToHom h` is the identity. `eqToHom_comp_of_refl` and `comp_eqToHom_of_refl` remove it when it appears immediately before, respectively after, another morphism in a composite: `eqToHom h ≫ g = g` and `f ≫ eqToHom h = f`. Both are obtained by reducing the transport to the identity and applying the appropriate identity law.

The module docstring also announces the absorption of a pair `eqToHom h ≫ eqToHom h.symm`; that lemma is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/EqToHomAbsorption.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.comp_eqToHom_comp_eqToHom_symm`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
