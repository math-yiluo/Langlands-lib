# Derived limits of truncation towers in an arbitrary model

Module `StacksFrontier.AlgebraicGeometry.Cohomology.TruncationTowerAnyModel`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isIso_to_isDerivedLimit_truncGETower` is Tag 0D6M at an arbitrary model `hD` of the derived category of modules over a ringed site. It concerns an object `E` and its tower `τ_{≥ -n}E`. Suppose every object of the site is covered by members of a set `B`, and each member `V` has a cofinal set `Cov V` of covers on whose pieces the `p`-th cohomology `moduleCohomology` of `H^{m-p}(E)` vanishes whenever `p > degreeBound V m`. If the product of the tower exists and a derived limit `L` is presented by a distinguished triangle, whose middle map is the difference between the identity and the transition maps on the product, then a map `c : E ⟶ L` inducing the canonical truncation maps is an isomorphism.

The proof transports the statement `isIso_to_isDerivedLimit_truncationGETower`, which is stated at the standard model, along the comparison equivalence of the two models. For an exact functor `F` between pretriangulated categories with t-structures that preserves `IsGE`, `truncGEComparison` is the canonical map `τ_{≥n}(F X) ⟶ F(τ_{≥n}X)`; `π_truncGEComparison` gives its compatibility with the truncation maps, `isIso_truncGEComparison` its invertibility when `F` also preserves `IsLE`, and `truncGEComparison_natTrans` its compatibility with the transition maps. For two models of `D(C)`, `modelHomologyIso` matches the homology functors, and `isGE_modelEquiv_obj` and `isLE_modelEquiv_obj` show that the comparison equivalence respects the canonical t-structures. `isZero_moduleCohomology_of_iso` moves the vanishing hypothesis across isomorphic sheaves. The equivalence carries the product, the difference map and the distinguished triangle, so the standard-model theorem applies there, and the conclusion is reflected back.

For a scheme `X` and `E` with quasi-coherent cohomology sheaves, `isIso_to_isDerivedLimit_truncGETower_of_isQuasicoherent` (Tag 08D3) applies this at the locally small model `Scheme.Modules.hasDerivedCategory`, with `B` the affine opens, the coverings by affine opens and the bound `0`, from vanishing of positive-degree cohomology of quasi-coherent modules on affine opens. It still takes the product, the presented derived limit and the compatible map `c` as inputs.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Cohomology/TruncationTowerAnyModel.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
