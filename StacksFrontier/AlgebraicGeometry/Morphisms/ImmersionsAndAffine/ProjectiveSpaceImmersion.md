# Immersing a quasi-affine scheme into relative projective space

Module `StacksFrontier.AlgebraicGeometry.Morphisms.ImmersionsAndAffine.ProjectiveSpaceImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_immersion_projectiveSpace`: a locally finite-type morphism f : X ⟶ S with quasi-affine source factors through an immersion into `StacksProjectiveSpace n S`, for some n. Construct the immersion into relative affine space (`exists_immersion_affineSpace`) and compose it with the standard affine chart of projective space at the zeroth homogeneous coordinate. The composite still lies over S. This is the special case of Stacks Tag 01VS in which the ample invertible sheaf is the structure sheaf, without the statement on the pullback of 𝒪(1); the file attaches no tag to it.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.3.3 | `exists_immersion_projectiveSpace` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/ImmersionsAndAffine/ProjectiveSpaceImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
