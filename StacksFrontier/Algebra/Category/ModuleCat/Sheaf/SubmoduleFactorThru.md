# Factoring through a submodule sheaf or presheaf

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SubmoduleFactorThru`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `N ⊆ M` be a submodule of a presheaf of R-modules, for a ring presheaf R, and let `f : P → M` satisfy `f_U(x) ∈ N(U)` for every U and `x ∈ P(U)`. `PresheafOfModules.Submodule.factorThru` gives the map `P → N` by restricting the codomain of each linear map `f_U`. Naturality follows by testing the underlying values in M; `factorThru_app_val` says the underlying value of each lifted section is `f_U(x)`. For a submodule of a sheaf of modules, `SheafOfModules.Submodule.factorThru` uses that same factorization on the underlying presheaves. The hypothesis is membership on every object, not just on stalks.

The module docstring also announces that the factorization composed with the inclusion of `N` is `f`, and that it is the unique such morphism; neither statement is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SubmoduleFactorThru.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 3 are kept. The 6 left out are not needed by the results for which the extract is made: `PresheafOfModules.Submodule.factorThru_ι`, `PresheafOfModules.Submodule.factorThru_ι_assoc`, `SheafOfModules.Submodule.eq_factorThru`, `SheafOfModules.Submodule.existsUnique_factorThru`, `SheafOfModules.Submodule.factorThru_ι`, `SheafOfModules.Submodule.factorThru_ι_assoc`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
