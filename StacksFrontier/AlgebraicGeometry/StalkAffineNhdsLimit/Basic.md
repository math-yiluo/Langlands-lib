# The local scheme as a limit of affine neighbourhoods

Module `StacksFrontier.AlgebraicGeometry.StalkAffineNhdsLimit.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme X and a point x, the affine open neighbourhoods of x (`AffineOpenNhds X x`, cut out by `affineOpenNhds`) form a cofiltered category, and their inclusions give the diagram `affineOpenNhdsDiagram` of affine schemes with affine transition maps; instances supply affineness, quasi-compactness and quasi-separatedness of its objects. `isColimitGermCocone`: the stalk 𝒪_{X,x} is the colimit of the rings of sections on those affine neighbourhoods (`affineOpenNhdsRingDiagram`), since every open neighbourhood contains an affine one (`exists_affineOpenNhds_le`), so the affine ones are cofinal.

`isLimitSpecStalkCone`: Spec 𝒪_{X,x}, with the canonical maps Spec 𝒪_{X,x} → W as legs (`specStalkCone`), is the limit of `affineOpenNhdsDiagram` in schemes. Spec, a right adjoint, turns the colimit of rings into a limit; `affineOpenNhdsDiagramIso` identifies the resulting diagram W ↦ Spec Γ(X, W) with the neighbourhood diagram, and `specMap_germ_isoSpec_inv` identifies the legs.

The module docstring also announces that the preimage of an open of X is the limit of its preimages, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StalkAffineNhdsLimit/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 22 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.fromSpecStalkOfMem_preimage`, `AlgebraicGeometry.instNonemptyAffineOpenNhds`, `AlgebraicGeometry.isLimitOpensSpecStalkCone`, `AlgebraicGeometry.specStalkCone_π_preimage`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
