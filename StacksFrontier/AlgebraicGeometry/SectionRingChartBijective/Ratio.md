# Extending functions with a prescribed section as denominator

Module `StacksFrontier.AlgebraicGeometry.SectionRingChartBijective.Ratio`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a nonvanishing open of a homogeneous section a of an ample invertible module, a regular function can be expressed as a global section divided by a positive power of a itself.

`Stacks.SectionRingChartBijective.exists_ratio_powSec_of_affine_cover` works for an invertible L with a finite cover by affine nonvanishing opens of homogeneous sections of degree N. For a of the same degree and g a function on its nonvanishing open, it gives m ≥ 1 and a homogeneous numerator t of degree N m with t restricting to g • aᵐ there, using `Stacks.SectionExtension.powSec`.

`exists_ratio_powSec` assumes L ample and takes a of any positive degree d. It gives positive integers N₀ and m and a numerator of degree d N₀ m, with denominator the m-th power of `powSec L a N₀`. This denominator represents a power of a in the graded section ring.

The proof uses the affine cover in a common degree, clears denominators using the local ratios of a to the cover generators, and kills the differences of local sections on affine overlaps before gluing. The power restriction formula keeps the prescribed denominator throughout.

The results give a ratio formulation of surjectivity in Tag 01PW for the structure sheaf under the stated cover or ampleness hypothesis.

## References

Stacks Project, Tag 01PW, Tag 01PV, and Tag 01CV.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionRingChartBijective/Ratio.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
