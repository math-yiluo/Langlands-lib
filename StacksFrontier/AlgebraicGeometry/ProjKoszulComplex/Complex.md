# The Koszul cochain complex of the projective coordinates

Module `StacksFrontier.AlgebraicGeometry.ProjKoszulComplex.Complex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring A, `koszulComplex` forms the Koszul complex of the homogeneous coordinates on polynomial projective n-space, with an arbitrary integral starting twist a. The degree-j term is the direct sum of copies of 𝒪(a+j) indexed by j-element subsets of the coordinates. Outside 0 through n+1 there are no indices and the term is zero.

`koszulCoeff` gives a matrix entry of the differential: from a subset to the subset obtained by adding coordinate i, it is multiplication by that coordinate with the Koszul sign; all other entries vanish. In the composite of consecutive differentials, terms adding two distinct coordinates in opposite orders cancel, since the multiplications commute and the signs are opposite. `koszulDiff_comp_koszulDiff` proves this identity and hence the cochain condition; `koszulComplex_d` identifies the differential of the complex in consecutive degrees with `koszulDiff`.

The module docstring also announces a count of the summands, binom(n+1, j) copies in degree j; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjKoszulComplex/Complex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 21 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjKoszulComplex.card_koszulIndexFin`, `Stacks.AlgebraicGeometry.ProjKoszulComplex.koszulComplex_X`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
