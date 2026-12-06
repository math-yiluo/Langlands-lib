# Support of a cokernel outside an isomorphism locus

Module `StacksFrontier.AlgebraicGeometry.ConfinedDevissage.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`supp_eq_empty_of_isZero` shows that a zero module sheaf has empty support: all sections are zero because its identity morphism is zero, and every stalk element is represented by a section. `notMem_supp_of_supp_restrict_eq_empty` then shows that empty support of a restriction to an open excludes all points of that open from the original support, using the identification of stalks under restriction.

If a morphism becomes an isomorphism on an open, `isZero_restrict_cokernel` shows that its cokernel restricts to zero there. Restriction preserves cokernels because it is a left adjoint, and the restricted map is an epimorphism. Thus `notMem_supp_cokernel_of_isIso_restrict` excludes the open from the support of the cokernel. These local statements are independent of Noetherianity and do not give a dévissage: the relative dévissage of Tag 01YH that the module docstring describes is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ConfinedDevissage/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 4 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
