# Transport of module sections along equal degrees

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedForgetColimits`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a family of sheaves of modules `X^i` indexed by ℤ and an equality `i = j`, `SheafOfModules.castHom` transports sections from `X^i(U)` to `X^j(U)` as an additive map. It commutes with scalar multiplication and restriction (`castHom_smul`, `castHom_naturality`), and a transported section is heterogeneously equal to the original (`heq_castHom`). The lemmas `SheafOfModules.Cofree.castHom_castHom` and `castHom_eq_castHom` identify successive transports and identify heterogeneously equal sections after transport into a common degree.

`SheafOfModules.gradedCast` is the same transport for an arbitrary family of types. For a right graded module, `SheafOfModules.GradedModule.smul_gradedCast_right` and `SheafOfModules.Cofree.smul_castHom_right` commute transport of the algebra input with transport of the output along the induced equality of summed degrees. The proofs reduce to equality reflexivity. The instances `SheafOfModules.hasBinProd` and `hasBinBiprod` give binary products and biproducts of ungraded module sheaves, the latter from preadditivity.

The differential graded algebras and modules, the functor forgetting the differential and its preservation of colimits, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedForgetColimits.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 130 declarations of the source file 12 are kept. The 118 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 6 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
