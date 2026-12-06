# The image of an ideal section in the structure sheaf

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.IdealTorsionFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space `X` and a morphism `i : I ⟶ 𝒪_X` of sheaves of modules, `Stacks.IdealTorsion.idealSection` sends `a ∈ I(U)`, for an open set `U`, to the ambient section of `𝒪_X` over `U` obtained by applying the component of `i` on `U`. The definition does not require `i` to be monic or `I` invertible. The torsion-freeness criteria described in the module docstring are not stated here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/IdealTorsionFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 56 declarations of the source file 3 are kept. The 53 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
