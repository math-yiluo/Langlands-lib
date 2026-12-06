# Affine weakly regular generators for a regular ideal sheaf

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.AffineRegular`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A regular sequence of sections on an open remains regular in the sheaf sense after restriction to a smaller open (`isRegularSequenceOn_of_le`). On an affine open U of a scheme X, a regular sequence of sections over U is weakly regular in Γ(X, U) (`isWeaklyRegular_of_isRegularSequenceOn`): membership in each preceding ideal is tested on the germs at the points of U. Only this direction is proved; the module docstring also announces the converse, which is not in the file. Consequently `isRegularIdealSheaf_iff_exists_affine_generators` characterizes a regular ideal sheaf J on X: around each point of the support of 𝒪_X/J, J is generated on an affine open by finitely many sections forming a weakly regular sequence in the ring of sections. The forward direction shrinks the given open to an affine one by the two lemmas above; the reverse direction is a lemma from elsewhere in the library.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularImmersion/AffineRegular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RegularIdealSheaf.isRegularSequenceOn_iff_isWeaklyRegular`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
