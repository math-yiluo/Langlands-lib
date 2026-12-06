# Transporting pointwise étaleness along an open immersion

Module `StacksFrontier.AlgebraicGeometry.FundamentalGroup.ExtendedEtale.PointwiseEtale`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an open immersion `j : X′ → X` and a morphism `f : X → S`, if `f ∘ j` is étale at x, then f is étale at `j(x)` (`Stacks.FundamentalGroup.ExtendedEtaleFold.etaleAt_of_etaleAt_isOpenImmersion_comp`). An affine neighbourhood witnessing étaleness of the composite maps isomorphically to its affine image. The restriction of f there is étale by this isomorphism, and the affine criterion on sections witnesses étaleness at `j(x)`. The results on unramifiedness and on points of a base change, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FundamentalGroup/ExtendedEtale/PointwiseEtale.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.FundamentalGroup.ExtendedEtaleFold.exists_preimage_of_mem_opensRange`, `Stacks.FundamentalGroup.ExtendedEtaleFold.unramifiedAt_isOpenImmersion_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
