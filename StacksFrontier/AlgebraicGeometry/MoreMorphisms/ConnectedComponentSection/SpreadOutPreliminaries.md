# Local tools for spreading a selected fibre open

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.SpreadOutPreliminaries`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file gives four preparations for spreading an open of a fibre. An open subscheme of a geometrically reduced morphism remains geometrically reduced (`geometricallyReduced_comp_opens`). A nonempty open of the fibre of a flat locally finitely presented morphism contains a point closed in the fibre where the morphism is Cohen–Macaulay (`exists_closed_cohenMacaulay_point_mem_opens`).

The lemma `exists_isCompact_opens_preimage_fiber_eq` cuts out the given fibre open by a quasi-compact open of the total scheme for a quasi-compact morphism locally of finite presentation, keeping it over a prescribed neighbourhood of the base point. Finally `exists_isAffine_elementary_refinement` refines an elementary étale neighbourhood by an affine one. The connectedness spread-out theorem itself is not proved here.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIA 1.1.2 | `exists_closed_cohenMacaulay_point_mem_opens` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/SpreadOutPreliminaries.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
