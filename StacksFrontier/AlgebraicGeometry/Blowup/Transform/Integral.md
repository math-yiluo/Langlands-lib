# An integral scheme has integral blowups in nonzero ideals

Module `StacksFrontier.AlgebraicGeometry.Blowup.Transform.Integral`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be integral and I a nonzero ideal sheaf. A standard blowup chart associated to a nonzero section of I has coordinate ring a subring of the localization of a domain away from that section, hence is integral (`isDomain_blowUpAffineChartRing`, `isIntegral_spec_blowUpAffineChartRing`). The map from the base affine ring to this chart ring is injective, so the chart generic point maps to the generic point of X (`blowUpToBase_genericPoint_blowUpAffineChart`). Charts of a zero section are empty, so every point of the blowup lies on a chart at a nonzero section (`exists_ne_zero_mem_range_blowUpAffineChart`). The open complement of the centre contains the base generic point (`genericPoint_notMem_supportSet`), and its inverse image is isomorphic to it. This irreducible open meets every nonempty open of the blowup by the chart generic-point calculation. With reducedness of the blowup, this gives `isIntegral_blowUp` (Tag 02ND).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02ND](https://stacks.math.columbia.edu/tag/02ND) | `isIntegral_blowUp` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 8.1.4 | `isIntegral_blowUp` | (i) integrality, blowup |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/Transform/Integral.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
