# A common-degree standard-open cover of Proj

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjStandardOpenCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a nonnegatively graded commutative ring and an open Y of its Proj, `CommonDegreeCover` records a positive degree d, a `Finset` of homogeneous elements of degree d, and the equality of opens saying that the intersections of their standard opens with Y have supremum Y; the standard opens themselves need not lie in Y. The structure records the cover as data. The predicate of a finite standard open covering of D₊(f), the existence of such a cover for every quasi-compact open and a chosen one, all announced by the module docstring, are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjStandardOpenCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 8 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Proj.commonDegreeCover`, `AlgebraicGeometry.Proj.exists_common_degree_finite_basicOpen_cover`, `ProjectiveSpectrum.IsStandardOpenCover`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
