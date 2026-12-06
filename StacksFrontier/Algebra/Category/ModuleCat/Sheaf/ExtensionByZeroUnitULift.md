# Raising the universe of sections of modules on a site

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExtensionByZeroUnitULift`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.SheafOfModules.presheafULift` sends a presheaf of modules over a fixed presheaf of rings to the presheaf with sections `ULift (M(U))`. It raises the value universe from `v` to `max v t` without changing the coefficients. Restrictions are semilinear because they are obtained by transport from the original restriction maps. Over a sheaf of rings, `Stacks.SheafOfModules.moduleULift` gives the corresponding functor on sheaves: the abelian-group universe lift preserves the sheaf condition. The extension-by-zero comparisons announced in the module docstring are not stated here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExtensionByZeroUnitULift.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 2 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
