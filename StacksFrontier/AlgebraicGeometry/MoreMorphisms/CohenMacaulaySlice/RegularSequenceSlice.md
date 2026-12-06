# Spreading a fibre-regular sequence to a flat regular slice

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.RegularSequenceSlice`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`Stacks.AlgebraicGeometry.exists_affineOpen_regularImmersion_of_isRegular_fiber`: given `Statement063I` and `Statement063W` (the statements of Stacks Tags 063I and 063W, taken as hypotheses), a sequence of germs regular in the fibre of a locally finitely presented morphism flat at x can be represented on an affine neighborhood of x by global sections, whose germs at x are the given ones. Their zero subscheme contains x, is a regular immersion, and is flat and locally of finite presentation over the base. It also remains a regular immersion after base change along any S' ⟶ S. This is Stacks Tag 06LI under these two hypotheses.

On an affine neighborhood inside the flat locus, fibre regularity yields regularity in the source stalk and flatness of its successive quotients; the two hypotheses then make the zero scheme a relative quasi-regular and regular immersion on an open neighbourhood of x (`exists_open_relativeQuasiRegular_ofIdealTop`). One shrinks to an affine open inside that neighbourhood, and the base-change statement follows from relative quasi-regularity.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/CohenMacaulaySlice/RegularSequenceSlice.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
