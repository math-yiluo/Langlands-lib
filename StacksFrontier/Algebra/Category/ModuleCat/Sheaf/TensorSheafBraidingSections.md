# Braiding on local tensor sections

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorSheafBraidingSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a presheaf of commutative rings on a site (C, J) whose underlying presheaf of rings is a sheaf (hypothesis `hO`), and assume that weak sheafification of abelian groups exists and that its weak equivalences are the locally bijective maps. For sheaves of modules M, N, an object U and sections s ∈ M(U), t ∈ N(U), `Stacks.SheafOfModules.tensorSectionsAt O hO U M N s t` is the section of M ⊗ N over U that the sheafification unit gives to s ⊗ t.

`Stacks.SheafOfModules.tensorSheafBraiding_tensorSectionsAt`: the symmetry `tensorSheafBraiding O hO M N` sends this section to the section of N ⊗ M given by t ⊗ s. It restates `tensorSections_braidingAt`.

`Stacks.SheafOfModules.braiding_tensorSectionsAt`: the same holds for the braiding `β_ M N` of the strict monoidal structure on these sheaves (`Strict.monoidalCategory` and `Strict.braidedCategory`, made local instances), after rewriting `β_ M N` as `tensorSheafBraiding O hO M N` by `braiding_eq_tensorSheafBraiding`.

The module docstring also announces a lemma that two spellings of the sheafification unit agree on local pure tensors; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorSheafBraidingSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.tensorSheafificationUnit_app_eq_tensorSectionsAt`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
