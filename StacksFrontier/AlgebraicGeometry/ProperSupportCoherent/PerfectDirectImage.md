# Pseudo-coherent derived direct images with proper support

Module `StacksFrontier.AlgebraicGeometry.ProperSupportCoherent.PerfectDirectImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a Noetherian scheme `S`, `isPseudoCoherent_of_derivedCategoryBBounded_isCoherent` turns a bounded object with coherent cohomology into a pseudo-coherent object: its cohomology is quasi-coherent, and boundedness above and coherence give the Noetherian criterion `isPseudoCoherent_iff_boundedAbove_coherent_homology` (Stacks, Tag 08E8).

For `f : X ⟶ S` locally of finite type, `isPseudoCoherent_derivedPushforward_of_isProperOver_supp` applies this to `Rf_*E` when `E` is bounded with coherent cohomology and the support of each cohomology sheaf is proper over `S`: the pseudo-coherence half of Stacks, Tag 08EV. The bounded coherent direct-image theorem `derivedCategoryBBounded_derivedPushforward_of_isProperOver_supp` is used with its affine-base coherence hypothesis `HigherDirectImageIsCoherentOverAffineBase`. Finite Tor dimension and perfectness are not asserted; the module docstring also lists an affine variant and the perfectness of `Rf_*E` under locally finite Tor dimension, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/PerfectDirectImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProperSupportCoherent.isPerfect_derivedPushforward_of_locallyHasFiniteTorDimension`, `Stacks.AlgebraicGeometry.ProperSupportCoherent.isPseudoCoherent_derivedPushforward_of_isAffineHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
