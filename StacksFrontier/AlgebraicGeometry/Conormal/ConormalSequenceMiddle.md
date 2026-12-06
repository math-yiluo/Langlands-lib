# The affine quotient model of an immersion

Module `StacksFrontier.AlgebraicGeometry.Conormal.ConormalSequenceMiddle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : Z → X be an immersion and U an affine open contained in the coborder of its range. The theorem `exists_affineModel_of_le_coborderRange` expresses the pullback over U as Spec(Γ(U,𝒪ₓ)/I) for an ideal I, with the map over U given by the quotient. The restriction is closed over this open, so the affine closed-immersion model applies. Consequently `surjective_app_of_le_coborderRange` gives surjectivity of the ring map on sections over U. The assertions do not construct a conormal sequence: the charts of a chain of immersions, the map of Tag 01R4 and the exactness results that the module docstring announces are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Conormal/ConormalSequenceMiddle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 2 are kept. The 36 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
