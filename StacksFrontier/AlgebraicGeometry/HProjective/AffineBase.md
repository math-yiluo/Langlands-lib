# Transporting ampleness from the whole open subscheme

Module `StacksFrontier.AlgebraicGeometry.HProjective.AffineBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The isomorphism `topPullbackIso` identifies a module L with the pullback of its restriction to the whole open subscheme along the inverse of the canonical inclusion isomorphism. It uses composition of pullbacks and the identity composite.

For invertible L, `isAmple_of_isAmple_restrictTop` transfers ampleness from that restriction to L: the inverse isomorphism is a quasi-compact immersion, so the pullback preserves ampleness, and the displayed isomorphism transports it to L. The affine-base applications announced in the module docstring, relative ampleness implying ampleness and part (2) of Tag 087S over an affine base, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/HProjective/AffineBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.HProjective.isAmple_of_isRelativelyAmple_of_isAffine`, `Stacks.HProjective.isHQuasiProjective_of_isQuasiProjective_of_isAffine`, `Stacks.HProjective.projectiveCompactification_of_isAffine_gap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
