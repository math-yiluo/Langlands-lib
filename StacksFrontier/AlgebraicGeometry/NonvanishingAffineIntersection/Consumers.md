# Affine nonvanishing opens inside affine opens

Module `StacksFrontier.AlgebraicGeometry.NonvanishingAffineIntersection.Consumers`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an invertible module and a global section, `isAffineOpen_of_le_affineOpen` proves that its nonvanishing open is affine when it is contained in some affine open. Apply the affine-intersection theorem (Tag 01PV) to the containing open and use that the intersection is the nonvanishing open itself.

`isAffineOfLeAffine` gives this criterion uniformly for global sections of positive tensor powers. With it, `isBasisAffineNonvanishing_of_isBasisNonvanishing` proves that if nonvanishing opens of positive powers form a basis, then the affine members form a basis. This is the implication from condition (3) to condition (4) of Tag 01Q3. The section-ring forms of Tag 01PV and the reduction of Tag 09NV announced in the module docstring are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NonvanishingAffineIntersection/Consumers.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.NonvanishingAffineIntersection.exists_affine_nvOpen_containing_finite_le`, `Stacks.NonvanishingAffineIntersection.isAffineOpen_inf_nvOpen`, `Stacks.NonvanishingAffineIntersection.isAffineOpen_nvOpen_of_le_affineOpen`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
