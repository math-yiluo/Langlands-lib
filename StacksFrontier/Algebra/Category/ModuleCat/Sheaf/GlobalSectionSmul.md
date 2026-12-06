# Global sections act on all module sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GlobalSectionSmul`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a sheaf of rings with commutative rings of sections. For a compatible family `f` of sections of `R`, `Stacks.SheafOfModules.globalSectionToEnd` gives a natural endomorphism of the identity functor on sheaves of `R`-modules, acting over `U` by `x ↦ f_U • x` (`globalSectionToEnd_apply`). Commutativity makes local multiplication linear over `R(U)`. Compatibility of the family and semilinearity of restriction make it a sheaf morphism; linearity of any module morphism makes this natural in the module sheaf.

For terminal `T`, `terminalSection` restricts `f ∈ R(T)` along the unique arrows `U → T` to obtain such a family. `terminalSectionToEnd` is the resulting endomorphism, and `terminalSectionToEnd_apply` gives its action by the restricted section. A terminal object is required only for the second formulation. The module universe is independent of the ring universe. The module docstring also lists formulas for the powers of these endomorphisms; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GlobalSectionSmul.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 5 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.globalSectionToEnd_mul_apply`, `Stacks.SheafOfModules.globalSectionToEnd_mul_of_val`, `Stacks.SheafOfModules.globalSectionToEnd_pow_apply`, `Stacks.SheafOfModules.terminalSectionToEnd_app_eq_zero`, `Stacks.SheafOfModules.terminalSectionToEnd_pow_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
