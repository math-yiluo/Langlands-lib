# Maps on sections after source restriction

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.Perfect`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → S, U ⊂ X open, V ⊂ S open, and W an open in the open subscheme U mapping into V. `AlgebraicGeometry.appLE_opens_ι_comp` identifies the section-ring map for the restricted morphism on V and W with the map for f on V and the image of W in X. The composition formula for section-ring maps reduces the intervening open-inclusion map to the identity. No perfectness or complete-intersection hypothesis is needed. The module docstring announces Stacks 069H, that local complete intersection morphisms are perfect, and its proof; neither is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/LocalCompleteIntersection/Perfect.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.locallyOfFinitePresentation_of_isLocalCompleteIntersectionMorphism`, `AlgebraicGeometry.locallyOfFiniteType_of_isLocalCompleteIntersectionMorphism`, `AlgebraicGeometry.perfect_of_forall_exists_open`, `AlgebraicGeometry.perfect_of_isLocalCompleteIntersectionMorphism`, `AlgebraicGeometry.pseudoCoherent_of_isLocalCompleteIntersectionMorphism`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
