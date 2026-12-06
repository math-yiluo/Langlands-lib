# Quasi-coherence and the general base-change comparison

Module `StacksFrontier.AlgebraicGeometry.RelativeSpecBaseChange.Quasicoherent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Affineness of X → S is preserved by base change to T (`isAffineHom_overPullback_hom`). For X affine over S, using the adjunction for algebra sheaves, the slice-category base-change adjunction and the relative spectrum correspondence, `baseChangeAlgebraHomEquiv` identifies maps out of the two comparison algebras into direct-image algebras of test schemes over T. It is given by precomposing with the comparison morphism (`bijective_comp_baseChangeAlgebraHom`).

For affine X → S, `isIso_baseChangeAlgebraHom_of_isQuasicoherent` proves that the comparison is invertible if the pulled-back algebra is quasi-coherent, by representing it as a direct-image algebra. Conversely, invertibility implies quasi-coherence since the direct-image algebra of the affine base change is quasi-coherent (`isQuasicoherent_algebraPullback_pushforwardAlgebra`). The final result, `isQuasicoherent_algebraPullback`, applies the converse to a quasi-coherent algebra represented by its relative spectrum: its pullback is quasi-coherent provided the comparison at that relative spectrum is an isomorphism, which is assumed, not proved. The module docstring also announces the comparison packaged as a natural transformation in the scheme over S, and the two equivalences as single iff statements; the natural transformation is not in the file, and of the equivalences only the two directions described here are.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeSpecBaseChange/Quasicoherent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 13 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AffineAlgebraEquivalence.baseChangeAlgebraNatTrans`, `Stacks.AffineAlgebraEquivalence.baseChangeProjection_comp_overMap`, `Stacks.AffineAlgebraEquivalence.isIso_baseChangeAlgebraHom_iff`, `Stacks.AffineAlgebraEquivalence.isQuasicoherent_algebraPullback_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
