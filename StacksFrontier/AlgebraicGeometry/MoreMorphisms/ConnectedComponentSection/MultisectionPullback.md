# Pullback and open-descent tools for a multisection

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.MultisectionPullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A finite locally free morphism is open and closed on underlying spaces (`finiteLocallyFree_isOpenMap_and_isClosedMap`). `compact_open_image_of_pullback_compatible_open` shows that for an open scheme map p, a quasi-compact open whose membership agrees along both projections of the self-pullback has open quasi-compact image and is the inverse image of that image. The self-pullback detects pairs of points over the same base point.

The file compares the fibre of the restriction of a morphism to an open of its source with the corresponding open of the original fibre, giving the Cartesian square, open embedding and image (`open_fiber_comparison_isPullback`, `open_fiber_comparison_isOpenEmbedding`, `open_fiber_comparison_range`). It also shows that the comparison maps of a base change along `π : P → Z` form cartesian squares (`pullback_map_isPullback_over_base`) and constructs the factorization of the relation of a multisection pullback through the double multisection (`exists_relation_factorization`, assembled with the two base changes in `exists_base_change_maps`). These are tools for descent of a chosen open, not the existence of a geometrically connected family.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIA 2.4.1 | `finiteLocallyFree_isOpenMap_and_isClosedMap` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/MultisectionPullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
