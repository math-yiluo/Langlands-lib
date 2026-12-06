# Coherent higher direct image for an H-projective morphism

Module `StacksFrontier.AlgebraicGeometry.LocallyProjectiveCoherentImage.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If the target is locally Noetherian, `isCoherent_rightDerived_of_isProjectiveMorphism` shows that the higher direct images of a coherent module under an H-projective morphism are coherent in each degree `q : ℕ`. Over an affine base, `isCoherent_rightDerived_of_isProjectiveMorphism_affineBase` transports H-projectivity along `T.isoSpec` to a morphism into the spectrum of the global sections, applies `Stacks.ProjCoherentCohomologyFinite.isCoherent_rightDerived_of_isProjectiveMorphism` there, and brings the conclusion back with `isCoherent_rightDerived_comp_isIso_iff`. For a general base, `IsProjectiveMorphism.restrict` shows that H-projectivity is preserved by restriction to an open of the target, because that restriction is isomorphic as an arrow to a base change (Tag 01WF). Coherence over the opens of an affine cover then implies coherence globally (`isCoherent_rightDerived_of_cover`). The theorem's stated input is H-projectivity of the morphism; the locally H-projective case of Tag 02O4, which the module docstring announces, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LocallyProjectiveCoherentImage/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 4 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.LocallyProjectiveCoherentImage.isCoherent_rightDerived_of_isLocallyProjective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
