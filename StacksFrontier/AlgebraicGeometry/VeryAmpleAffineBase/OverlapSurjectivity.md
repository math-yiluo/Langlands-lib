# Surjectivity and closed immersion on a basic open

Module `StacksFrontier.AlgebraicGeometry.VeryAmpleAffineBase.OverlapSurjectivity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `g : X ⟶ Y`, U an open of Y and W = g⁻¹(U). For t ∈ Γ(Y, U) with image t' ∈ Γ(X, W), `preimage_basicOpen_eq` identifies g⁻¹(D(t)) with the basic open D(t') of X. `resBasicOpen` is the restriction of a section to its own basic open.

`surjective_appLE_basicOpen_of_closure`: let U be affine. If Γ(X, D(t')) is generated as a ring by the restrictions of the images of Γ(Y, U) and an inverse w of the restriction of t', then the map on sections from D(t) to D(t') is surjective. The restrictions of images are in its range by functoriality, and w is the image of the inverse of t on D(t), since Γ(Y, D(t)) is the localization of Γ(Y, U) at t and inverses are unique. If D(t') is affine too, `isClosedImmersion_morphismRestrict_basicOpen` turns this into a closed immersion g restricted over D(t), by `Stacks.FiniteFactorization.isClosedImmersion_morphismRestrict`.

The module docstring also announces a lemma that the restriction of t' to D(t') is a unit; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/VeryAmpleAffineBase/OverlapSurjectivity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.OverlapSurjectivity.isUnit_res_appLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
