# Canonical flat base change in degree zero

Module `StacksFrontier.AlgebraicGeometry.FlatBaseChangeCohomology.AffineDegreeZero.Modules`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a cartesian square `IsPullback g' f' f g` with `g : S' ⟶ S` flat and `f : X ⟶ S` quasi-compact and quasi-separated, `isIso_baseChangeNatTrans_of_flat` proves that the canonical map `g^* f_* F ⟶ f'_* g'^* F` is invertible for quasi-coherent F.

`baseChangeNatTrans_app_top_pullbackSectionsHom` computes the canonical comparison on pulled-back global sections by the adjunction-unit and pushforward-square formulas. On affine bases S and S', with X quasi-compact and quasi-separated, `isIso_baseChangeNatTrans_of_isAffineBases` compares the two global section modules via extension of scalars; the map agrees on pure tensors with the flat base-change section isomorphism and therefore is bijective on global sections. The two sheaves on the affine base are quasi-coherent, so global sections detect invertibility. The affine-base reduction transports that conclusion to arbitrary bases. This result identifies the actual canonical comparison, not just some isomorphism of its source and target.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/AffineDegreeZero/Modules.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.FlatBaseChangeCohomology.appLE_top_id`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
