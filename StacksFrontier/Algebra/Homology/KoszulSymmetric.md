# The Koszul symmetry on cochain complexes

Module `StacksFrontier.Algebra.Homology.KoszulSymmetric`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C` be a symmetric monoidal preadditive category whose tensor product is additive in each variable, with zero object and the graded tensor and colimit hypotheses needed for the monoidal structure on integer-indexed cochain complexes. The tensor is the total complex of the termwise tensor product. On its summand `K^p ⊗ L^q`, `CochainComplex.koszulBraiding` takes the base symmetry into the swapped summand, multiplied by `(-1)^(pq)`.

The degreewise isomorphisms commute with the total differential. To check this, one checks the two differential terms on each summand, using naturality in the base category and the signs in the total complex. The forward hexagon reduces on each triple summand to the base hexagon and `p(q+r) = pq+pr`. Applying the swap twice gives the identity because the base symmetry squares to the identity and the two sign exponents add to an even integer. Taking inverses gives the reverse hexagon.

`CochainComplex.symmetricCategory` packages the braiding, its naturality in both arguments, the two hexagons and the symmetry as structure data. Its hypotheses include the fourfold graded-tensor extensionality condition, which the reverse hexagon also uses. It is a definition, not an instance. The module docstring also announces a separate braided structure and a lemma computing the braiding of `symmetricCategory`; neither is in the file.

References: [Stacks Project, Tag 0FNI](https://stacks.math.columbia.edu/tag/0FNI) and [Tag 0GWR](https://stacks.math.columbia.edu/tag/0GWR).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/KoszulSymmetric.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 33 are kept. The 3 left out are not needed by the results for which the extract is made: `CochainComplex.braidedCategory`, `CochainComplex.koszulBraidingX_symm`, `CochainComplex.symmetricCategory_braiding`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
