# Descent of quasi-compact opens over an algebraic extension

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometrically.QuasiCompactOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an algebraic extension K/k and a k-scheme X, `AlgebraicGeometry.exists_finite_subextension_descending_isCompact_open` says that a quasi-compact open V ⊆ X_K is the inverse image of a quasi-compact open V_E ⊆ X_E for some finite intermediate field E ⊆ K. The morphism X_K → X_E commutes with the projections to X and to the field spectra.

`FExt` is the filtered category of finite subextensions; the compositum of two is again finite. `fextCoconeIsColimit` identifies K as their colimit by evaluating a compatible cocone on a finite stage containing each element and using a common stage for sums and products. `fextSpecConeIsLimit`, `fextOverConeIsLimit` and `fextPullbackConeIsLimit` give the corresponding limits of spectra, spectra over k, and base changes of X. The transition maps are affine by `fextPullbackTransition_isAffineHom`, so quasi-compact opens descend in this inverse limit. The open need not itself be affine, and X need not be quasi-compact. The module docstring also announces an open subgroup of the Galois group stabilizing the open, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [04KU](https://stacks.math.columbia.edu/tag/04KU) | `exists_finite_subextension_descending_isCompact_open` | part (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometrically/QuasiCompactOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 30 declarations of the source file 22 are kept. The 8 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_open_subgroup_fixing_isCompact_open`, `AlgebraicGeometry.galoisActionIso`, `AlgebraicGeometry.galoisActionIso_comp_desc`, `AlgebraicGeometry.galoisActionIso_fst`, `AlgebraicGeometry.galoisActionIso_fst_assoc`, `AlgebraicGeometry.galoisActionIso_snd`, `AlgebraicGeometry.galoisActionIso_snd_assoc`, `AlgebraicGeometry.specMap_intermediateField_val`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
