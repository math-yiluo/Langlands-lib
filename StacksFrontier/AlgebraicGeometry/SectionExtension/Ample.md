# Extending functions as ratios of sections of an ample line bundle

Module `StacksFrontier.AlgebraicGeometry.SectionExtension.Ample`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a scheme with an ample invertible module L, a function on the nonvanishing open of a section of a positive tensor power of L is a ratio of global sections.

## Results

- `Stacks.SectionExtension.exists_common_degree_affine_cover` starts with an ample L and a homogeneous section of positive degree n. It gives a replacement section with the same nonvanishing locus and a finite family whose nonvanishing opens are affine and cover the scheme. All sections have a common positive degree divisible by n.
- `exists_ratio_of_affine_cover` takes a finite affine cover by nonvanishing opens of sections in the same degree as a. Given a function g on the nonvanishing open of a, it supplies global sections t and σ of a common tensor power of L with σ nowhere vanishing on that open and t = g • σ there.
- `isSectionRatio_of_isAmple` deduces `IsSectionRatio` for ample L. `nvLocus_powSec_of_one_le` also shows that every positive power made with `powSec` has the original nonvanishing locus, using `nvLocus_powSec_one` for the first power.

Ampleness supplies affine opens, quasi-compactness gives a finite subcover, and taking powers puts the sections in a common degree. The proof clears denominators on each affine open and kills disagreements on the affine intersections by a uniform additional power before gluing, using `resTop_sectionPow` to compare the powers of the local generators.

## Scope

Under ampleness, `isSectionRatio_of_isAmple` proves a weaker form of the structure-sheaf case of the surjectivity in Tag 01PW: the denominator need not be a power of the given section. The assertion permits any denominator of the same degree as the numerator that is nowhere vanishing on the open. The gluing proof uses affine intersections in place of a quasi-separatedness hypothesis.

## References

Stacks Project, Tag 01PW, Tag 01PV, Tag 01PS, Tag 01Q3, Tag 01CV, and Tag 01CY.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionExtension/Ample.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 15 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SectionExtension.resTop_eq_resTop`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
