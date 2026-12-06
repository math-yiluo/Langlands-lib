# Affine intersections with a nonvanishing locus

Module `StacksFrontier.AlgebraicGeometry.NonvanishingAffineIntersection.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module M with a global section s, `isAffineOpen_inf_nonvanishingOpen` proves that any affine open U meets the nonvanishing open Xₛ in an affine open (Tag 01PV). Thus inverse images of affine opens along Xₛ → X are affine, the affine-preimage assertion of Tag 01SF.

On a basic open inside a chart trivializing M, the nonvanishing locus is principal. The set `cutters` consists of functions on U whose basic opens cut Xₛ into affine opens. Such basic opens cover U, so `span_cutters_eq_top` says their functions generate the unit ideal. Their restrictions to U ∩ Xₛ still generate the unit ideal and have affine basic opens, so the basic-open criterion gives affineness. The quasi-compactness conclusions announced in the module comment are not statements of this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01PV](https://stacks.math.columbia.edu/tag/01PV) | `isAffineOpen_inf_nonvanishingOpen` |  |
| [01SF](https://stacks.math.columbia.edu/tag/01SF) | `isAffineOpen_inf_nonvanishingOpen` | affineness of the inclusion j : X_s -> X, i.e. preimages of affine opens under j |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.5.8 | `isAffineOpen_inf_nonvanishingOpen` |  |
| SGA | 6 II 2.2.3.1 | `isAffineOpen_inf_nonvanishingOpen` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NonvanishingAffineIntersection/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.NonvanishingAffineIntersection.isCompact_nonvanishingLocus`, `Stacks.NonvanishingAffineIntersection.isCompact_nonvanishingOpen`, `Stacks.NonvanishingAffineIntersection.mem_cutters_iff`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
