# Invertibility of twists on projective space

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpaceSectionMultiplication`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme `S`, `n : ℕ` and `d : ℤ`, the instance `isInvertible_twistOver` says that the twist `𝒪(d)` on `ℙⁿ_S` is invertible in the sense of `AlgebraicGeometry.SheafOfModules.IsInvertible`, over the structure sheaf written as `(projectiveSpaceOver n S).sheaf.obj`. It is the instance `isInvertibleModule_twistOver`, which states the same property with the structure presheaf written as `X.presheaf`, restated at this spelling, which instance search does not reach by unfolding. No multiplication-by-section morphism or exact sequence, which the module docstring announces, is constructed here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpaceSectionMultiplication.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 1 are kept. The 22 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
