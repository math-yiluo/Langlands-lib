# The image of a quasi-affine scheme in the spectrum of its functions

Module `StacksFrontier.AlgebraicGeometry.LimitApproxJoin.OpensRange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a scheme and r a global section; D(r) denotes the basic open of r in Spec Γ(X, ⊤).

`Scheme.range_SpecMap_res_basicOpen`: for X quasi-compact and quasi-separated, the image of the spectrum of the restriction Γ(X, ⊤) ⟶ Γ(X, X.basicOpen r) is D(r), as a set. It feeds Mathlib's qcqs localization lemma into the description of the image of a localization map.

For quasi-affine X, `Scheme.basicOpen_le_opensRange_toSpecΓ` shows that D(r) lies in the image of `X.toSpecΓ` when `X.basicOpen r` is affine, since the spectrum of the restriction factors through X. Conversely `Scheme.isAffineOpen_basicOpen_of_basicOpen_le_opensRange` shows that `X.basicOpen r` is affine when D(r) lies in that image, because `X.toSpecΓ` carries it onto D(r).

Let f : ι → Γ(X, ⊤) be a family whose basic opens are affine and cover X. `Scheme.isQuasiAffine_of_iSup_basicOpen_eq_top` shows that such a family makes a quasi-compact X quasi-affine. For quasi-affine X, `Scheme.opensRange_toSpecΓ_eq_iSup_basicOpen` identifies the image of `X.toSpecΓ` with the union of the D(f l): one inclusion is the previous lemma, the other uses that the inverse image of D(f l) is `X.basicOpen (f l)`.

`isOpenImmersion_toSpecΓ_comp_of_opensRange_eq` takes that equality as a hypothesis, and `isOpenImmersion_toSpecΓ_comp` takes the affine covering family instead. Both conclude that `X.toSpecΓ ≫ h` is an open immersion for a morphism h out of Spec Γ(X, ⊤) whose restriction to the union of the D(f l) is an open immersion, by factoring `X.toSpecΓ` through its image. The index type ι may lie in any universe.

The file cites Stacks Project Tags 07RN, 01P6, 01P7 and 01Z9.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxJoin/OpensRange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
