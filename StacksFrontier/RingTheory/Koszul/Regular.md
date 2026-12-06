# Regular sequences and Koszul regularity

Module `StacksFrontier.RingTheory.Koszul.Regular`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f be a finite sequence in a commutative ring R and M an R-module.

- `Koszul.IsKoszulRegularOn.isH1RegularOn` and `Koszul.IsKoszulRegular.isH1Regular`: Koszul regularity, on M or on R, implies H₁-regularity, by taking degree one.
- `Koszul.isKoszulRegularOn_and_isKoszulRegular_of_regular`: if `List.ofFn f` is weakly regular on M (each entry acts injectively on M modulo the preceding entries), then f is Koszul-regular on M; hence an M-regular sequence is Koszul-regular on M, and a regular sequence in R is Koszul-regular. The proof is induction on the length: the Koszul complex of `Fin.snoc f a` with coefficients in M is a cone of multiplication by a, and injectivity of a on degree-zero homology, which is M modulo the ideal of f, gives exactness in the new degrees.
- `Koszul.isH1RegularOn_and_isKoszulRegularOn_snoc_mul`: if `Fin.snoc s f` and `Fin.snoc s g` are both H₁-regular on M, so is `Fin.snoc s (f * g)`, and likewise for Koszul regularity on M. The proof tensors with M the homotopy equivalence of `Koszul.exists_homotopyEquiv_koszulComplex_snoc_mul_mappingCone` and uses the long exact homology sequence of the cone.

The file also holds `Koszul.koszul_d_one`, the Koszul differential on the first exterior power as evaluation of the functional, and the map `Koszul.quotNatAddL` that keeps the last m coordinates of a vector in `Fin (n + m) → A` and reduces them modulo an ideal. The module docstring also announces results on concatenations, on quotients by the initial terms and on intersections of ideals (Tags 0668, 068L, 0665, 0666); none of them is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0CEM](https://stacks.math.columbia.edu/tag/0CEM) | `IsKoszulRegularOn.isH1RegularOn` | (1) |
| [0CEM](https://stacks.math.columbia.edu/tag/0CEM) | `IsKoszulRegular.isH1Regular` | (2) |
| [062F](https://stacks.math.columbia.edu/tag/062F) | `isKoszulRegularOn_and_isKoszulRegular_of_regular` |  |
| [062G](https://stacks.math.columbia.edu/tag/062G) | `isH1RegularOn_and_isKoszulRegularOn_snoc_mul` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/Regular.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 61 declarations of the source file 36 are kept. The 25 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
