# Dividing tensor sections by trivializing sections

Module `StacksFrontier.AlgebraicGeometry.Segre.DivBySectionTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed space with local stalk rings, and `F`, `G` invertible modules on it whose tensor `F ⊗ G` is also invertible (all three are instance hypotheses). For global sections `sF` of `F` and `sG` of `G`, an open `V` on which both are nonvanishing is one on which `sF ⊗ sG` is nonvanishing (`Stacks.SheafOfModules.le_nonvanishingOpen_tensorSections`, from `nonvanishingLocus_tensorSections`). For further global sections `tF`, `tG`, the quotient on `V` (`divBySection`) satisfies `(tF ⊗ tG) / (sF ⊗ sG) = (tF / sF) · (tG / sG)` (`Stacks.SheafOfModules.divBySection_tensorSections`). The proof applies the uniqueness clause `divBySection_eq_of_smul_eq`: the product times `sF ⊗ sG` is `((tF/sF) • sF) ⊗ ((tG/sG) • sG)` because scalars move across an elementary tensor, and each factor is the defining property of its quotient.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Segre/DivBySectionTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
