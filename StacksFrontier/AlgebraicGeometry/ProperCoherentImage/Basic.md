# Reducing proper direct-image coherence to an affine base

Module `StacksFrontier.AlgebraicGeometry.ProperCoherentImage.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`HigherDirectImageIsCoherent` is the assertion that all higher direct images of coherent modules along proper morphisms to locally Noetherian schemes are coherent (the first assertion of Stacks, Tag 02O5), with higher direct images taken as `Functor.rightDerivedPlus` in degree i ≥ 0. `HigherDirectImageIsCoherentOverAffineBase` asks for the same result only over affine bases.

`isCoherent_higherDirectImage_of_cover`, for any f : X → S, module F and family of opens V covering S: if the p-th higher direct image of F restricted to f⁻¹(V i) along f ∣_ V i is coherent for every i, then the p-th higher direct image of F along f is coherent. It is `ProjectiveCoherentImage.isCoherent_higherDirectImage_of_cover` with its gluing hypothesis supplied by `Modules.isCoherent_of_restrict`. Then `higherDirectImageIsCoherent_of_overAffineBase` applies this to the affine opens of the base: properness and local Noetherianity restrict on the base, and coherence restricts to the inverse-image opens. The affine-base assertion remains a hypothesis in the resulting pointwise theorem `isCoherent_higherDirectImage_of_isProper`. The module docstring also announces the converse implication (so an equivalence), the ordinary direct-image assertion and a reduction of Tag 02O4 to its projective case; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperCoherentImage/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.ProperCoherentImage.higherDirectImageIsCoherent_iff_overAffineBase`, `AlgebraicGeometry.ProperCoherentImage.isCoherent_higherDirectImage_of_locallyProjective`, `AlgebraicGeometry.ProperCoherentImage.isCoherent_pushforward_of_isProper`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
