# Projective chart sections and Laurent monomials

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.ChartSectionsComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the degree-d twist on Proj R[T₀,…,Tₙ], each nonempty finite set s of coordinate indices determines the open at the product of its variables. `chartSectionsAddEquiv` identifies sections on it with the degree-d piece in the localization at that product, by matching two descriptions of the graded piece using homogeneous fractions. `chartSectionsAddEquivTwistChart` further identifies it with the Laurent monomial chart.

If s ⊆ t, `chartLocalizedMap` compares the two localizations. On a fraction with denominator a power of the product over s, `chartLocalizedMap_mk` rewrites it with the corresponding power of the product over t by multiplying its numerator by the matching power of the product over t∖s. Clearing denominators proves the formula and yields the R-linear form of the map. The Laurent monomial represented by a fraction is unchanged under that map.

The sections comparison sends restriction from the s chart to the t chart to the corresponding localization map. Under the Laurent monomial identifications it is the inclusion of the submodule for s into that for t (`chartSectionsAddEquivTwistChart_map_homOfLE`). Thus the comparison is compatible with inclusions of charts; it is not a cohomology computation.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/ChartSectionsComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 27 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpace.Cohomology.coe_chartSectionsAddEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
