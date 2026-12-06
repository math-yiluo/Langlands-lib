# Viewing a ringed space as a ringed site

Module `StacksFrontier.AlgebraicGeometry.RingedSpace.KFlatResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`ringedSite` reads a ringed space `X` (in `RingedSpace.{u, u}`) as a ringed site: the poset of opens of `X`, its open-cover Grothendieck topology and the unchanged structure sheaf. It is an abbreviation, so that the sheaf of rings of the associated site reduces to the original sheaf. This is the only declaration of the file: the module docstring announces the identification of the two sheaves of rings and the existence of a K-flat resolution of every complex of `𝒪_X`-modules, which are not in the file, and the standing instance hypotheses after `ringedSite` are used by no declaration.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RingedSpace/KFlatResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.exists_isKFlat_quasiIso`, `AlgebraicGeometry.RingedSpace.ringSheaf_ringedSite`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
