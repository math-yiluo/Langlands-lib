# Higher direct images along an affine morphism vanish

Module `StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `f : X ⟶ S` is affine and `F` is a quasi-coherent module on `X`, every positive-degree higher direct image `Rⁱ f_* F` (the `rightDerivedPlus` of `Scheme.Modules.pushforward f`) is zero. `isZero_rightDerived_pushforward_of_isAffineHom` proves this for integer degrees `i > 0` from `isZero_rightDerivedPlus_pushforward_of_isAffineHom`, the case of a natural degree `n > 0`. This is [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC).

The higher direct image is the sheafification of the presheaf `V ↦ Hⁱ(f⁻¹(V), F)`. This presheaf vanishes on the affine opens of `S` because their preimages are affine and positive-degree cohomology of quasi-coherent modules vanishes on affine opens. That vanishing ([Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)), `Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen`, is imported and re-exported into this namespace, not proved here. By `isZero_stalk_of_isZero_on_basis`, a presheaf of abelian groups that is zero on a basis has zero stalks, since each germ has a representative on a basis open. Sheafification preserves stalks, so the sheafification is zero; the comparison with the underlying abelian sheaf then gives the desired zero module sheaf.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01XC](https://stacks.math.columbia.edu/tag/01XC) | `isZero_rightDerived_pushforward_of_isAffineHom` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineCohomologyVanishing/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.Affine.cechCohomologyIsZero_standardOpenCover`, `Stacks.Cohomology.Affine.exists_standardOpenCover_refines`, `Stacks.Cohomology.Affine.isStandardOpenCoverOfSpectrum_iff_iSup_basicOpen_eq`, `Stacks.Cohomology.Affine.standardOpenCover`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
