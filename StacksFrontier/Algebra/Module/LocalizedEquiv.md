# Localizing a linear equivalence

Module `StacksFrontier.Algebra.Module.LocalizedEquiv`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring R, a submonoid S and an R-linear equivalence e : M ≃ N, `Module.localizedEquiv` gives an equivalence between the localized modules, linear over S⁻¹R. It identifies each localization with extension of scalars to S⁻¹R, applies the tensor product of the identity and e, and returns to the localized module model.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Module/LocalizedEquiv.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
