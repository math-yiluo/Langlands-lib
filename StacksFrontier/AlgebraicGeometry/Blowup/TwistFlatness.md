# Flatness of invertible sheaves of modules

Module `StacksFrontier.AlgebraicGeometry.Blowup.TwistFlatness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed space X, `Stacks.SheafOfModules.isFlat_of_isInvertible` shows that an invertible sheaf of modules L is flat. Flatness is tested on stalks (Tag 05NE). By Tag 0B8K each stalk `L_x` is an invertible `𝒪_{X,x}`-module, hence finitely generated projective and so flat. The one further step identifies the hand-built `𝒪_{X,x}`-module structure on the stalk with Mathlib's, via `stalkModule_eq`.

The module docstring also announces that every twist `𝒪(q)` on the affine blowup is flat and that `𝒪(q)[0]` is K-flat; those results are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/TwistFlatness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Blowup.isFlat_twistingSheaf_reesGrading`, `Stacks.Blowup.kFlat_singleFunctor_twistingSheaf_reesGrading`, `Stacks.Blowup.kFlat_single_twistingSheaf_reesGrading`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
