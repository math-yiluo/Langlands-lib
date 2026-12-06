# Local trivializations and invertibility of Proj twists

Module `StacksFrontier.AlgebraicGeometry.ProjInvertibleLocus.Locality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

On a ringed site with weak sheafification for abelian presheaves and with sheafification equivalences characterized by local bijectivity, `isInvertible_of_coversTop_iso_unit` proves tensor invertibility of a module trivialized on a family covering the terminal presheaf. Local trivializations give rank-one dual bases. The dual module is defined globally, and its evaluation pairing becomes invertible upon sheafification by local bijectivity.

On `Proj S` for a nonnegatively graded commutative ring, `ratioCover` consists of the opens `D₊(pq)` with `p ∈ S_{e+d}`, `q ∈ S_e`; their union is the ratio locus by `iSup_ratioCover`, and they cover `Proj S` exactly when that locus is everything (`coversTop_ratioCover_iff`). If that locus is all of `Proj S`, `isInvertible_twistingSheaf_of_ratioLocus_eq_top` uses the trivializations by `(p/q)ⁿ` to prove `𝒪(dn)` invertible for any `n ∈ ℤ`. Degree-one algebra generation supplies this cover at `d = 1`, giving `isInvertible_twistingSheaf_of_adjoin_degree_one`. The result asserts invertibility of the sheaves, not the multiplication part of goodness of an open.

The module docstring also announces variants on the site of opens and on an open of a scheme, a comparison with local triviality, and invertibility on the ratio locus without a covering hypothesis; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 2.5.8 | `isInvertible_twistingSheaf_of_ratioLocus_eq_top` | Case U_d = Proj S |
| EGA | II 3.2.5 | `isInvertible_twistingSheaf_of_ratioLocus_eq_top` | Second assertion |
| EGA | II 8.6.4 | `isInvertible_twistingSheaf_of_adjoin_degree_one` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjInvertibleLocus/Locality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 6 are kept. The 8 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjInvertibleLocus.isGoodOpen_ratioLocus_of_isIso_mul`, `Stacks.AlgebraicGeometry.ProjInvertibleLocus.isInvertible_of_coversTop_nonempty_iso_unit`, `Stacks.AlgebraicGeometry.ProjInvertibleLocus.isInvertible_of_iSup_eq_top`, `Stacks.AlgebraicGeometry.ProjInvertibleLocus.isInvertible_of_onSpace`, `Stacks.AlgebraicGeometry.ProjInvertibleLocus.isInvertible_pullback_of_iSup_eq`, `Stacks.AlgebraicGeometry.ProjInvertibleLocus.isInvertible_pullback_twistingSheaf_ratioLocus`, `Stacks.AlgebraicGeometry.ProjInvertibleLocus.overIsoUnitOfLE`, `Stacks.AlgebraicGeometry.ProjInvertibleLocus.ratioLocus_le_whereInvertible_of_isIso_mul_ratioLocus`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
