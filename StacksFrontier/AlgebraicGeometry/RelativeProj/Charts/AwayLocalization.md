# Localizing standard Proj charts at a degree-zero element

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Charts.AwayLocalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsAwayDegreewise` for a graded map and an element g records that g maps to a unit, every homogeneous target element lifts in its own degree after multiplication by a power of the image of g, and homogeneous elements in the kernel are killed by powers of g.

If g has degree zero and b is homogeneous, `isLocalization_awayMap` shows that the degree-zero homogeneous chart ring at the image of b is the localization of the chart ring at b away from the element g/1 (`chartElem`). Homogeneous fraction representatives, same-degree lifting, and the kernel condition give the surjectivity-after-clearing-denominators and equality tests for this localization; that g/1 becomes a unit uses `isUnit_chartElem`, which says that u/1 is a unit for a degree-zero unit u.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Charts/AwayLocalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
