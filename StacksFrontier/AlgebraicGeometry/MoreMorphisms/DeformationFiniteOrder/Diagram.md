# Residue-field isomorphism from a surjective stalk map

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.DeformationFiniteOrder.Diagram`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a morphism of schemes and x ∈ X. If 𝒪_{Y,f(x)} → 𝒪_{X,x} is surjective, `Stacks.Thickenings.isIso_residueFieldMap_of_surjective_stalkMap` proves κ(f(x)) → κ(x) invertible. The field map is injective. To see surjectivity, lift a residue class to the source-scheme stalk, then lift that section germ along the stalk map and take its residue. No thickening or flatness is assumed. The module docstring describes flat deformation diagrams and the comparison of their fibres, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/DeformationFiniteOrder/Diagram.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 1 are kept. The 27 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
