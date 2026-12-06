# Regular ideal sheaves and immersions are quasi-regular

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularIdealSheaf.RegularToQuasiRegular`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A weakly regular finite sequence in a commutative ring is quasi-regular (`RegularIdealSheaf.isQuasiRegular_ofFn_of_isWeaklyRegular`): it is Koszul-regular, hence `H₁`-regular, hence quasi-regular. For a regular ideal sheaf on a scheme, `RegularIdealSheaf.isQuasiRegularIdealSheaf_of_isRegularIdealSheaf` uses affine charts with weakly regular generators and applies that implication to obtain a quasi-regular ideal sheaf. For a regular immersion, `isQuasiRegularImmersion_of_isRegularImmersion` applies it to the defining ideal of its closed factorization into an open of the target. These implications do not assert converses.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularIdealSheaf/RegularToQuasiRegular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
