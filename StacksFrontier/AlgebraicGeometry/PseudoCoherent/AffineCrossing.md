# Pseudo-coherence after pushforward on affine schemes

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.AffineCrossing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring map R → S inducing a closed immersion of spectra, `isPseudoCoherentFromAfterPushforward_specMap_tilde_iff` tests degree-m pseudo-coherence after pushforward of the sheaf of an S-module placed in degree zero. It is equivalent to degree-m pseudo-coherence of that module viewed over R by restriction of scalars. The proof uses the description of pushforward of the associated sheaf on affine schemes and the comparison between module and sheaf pseudo-coherence. The case of S itself gives the test for the structure sheaf (`isPseudoCoherentFromAfterPushforward_specMap_unit_iff`).

The file also proves that the structure sheaf in degree zero is pseudo-coherent (`RingedSpace.isPseudoCoherent_singleFunctor_unit`), that pseudo-coherence is equivalent to the degree-m condition for every m (`RingedSpace.isPseudoCoherent_iff_forall`), and that an R-module is m-pseudo-coherent exactly when its associated sheaf on Spec R, placed in degree zero, is (`RingedSpace.isPseudoCoherentFrom_singleFunctor_tilde_iff`, Stacks 08E7 for a module); the last is the comparison used above. Pushforward along a scheme isomorphism preserves and reflects the degree-m condition (`isPseudoCoherentFrom_pushforward_isIso_iff`): the forward half of Stacks 09VA is applied to the isomorphism and to its inverse, whose pushforwards of the structure sheaf are the structure sheaf (`pushforwardUnitIso`). The closed-immersion condition consequently transports across isomorphisms of source and target (`isPseudoCoherentFromAfterPushforward_precomp_isIso_iff`, `isPseudoCoherentFromAfterPushforward_postcomp_isIso_iff`, and `isPseudoCoherentFromAfterPushforward_conj_unit_iff` for the structure sheaf).

The module docstring also announces the condition at an arbitrary closed immersion of affine schemes and the resulting side condition of Stacks 09VA; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/AffineCrossing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 17 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.isPseudoCoherentFromAfterPushforward_unit_iff_of_isAffine`, `AlgebraicGeometry.Scheme.Modules.isPseudoCoherent_singleFunctor_pushforward_unit_of_isAffine`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
