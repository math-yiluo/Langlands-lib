# An additive functor and the total complex of a bicomplex

Module `StacksFrontier.Algebra.Homology.MapTotalComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive functor `G : C ⥤ D` between preadditive categories and a bicomplex `K`, assume that both `K` and the termwise image `G(K)` have total complexes for the same total shape, whose index type has decidable equality. In `HomologicalComplex₂.TotalMap`, the map `totalMap : Tot(G(K)) ⟶ G(Tot(K))` is defined in each degree by applying `G` to the inclusions of the summands. Compatibility with the differential follows by checking the two component differentials on each summand.

`isIso_totalMapf_of_isColimit` gives the general criterion: the comparison is invertible in a degree n as soon as the images under `G` of the summand inclusions of total degree n exhibit a coproduct. The inverse is induced by the inclusions into `Tot(G(K))`. In particular, preservation by `G` of coproducts indexed by the fibre of bidegrees over n suffices (`isIso_totalMapf`). Degreewise invertibility gives `totalIsoOfIsIso`; imposing coproduct preservation in every degree gives `totalIso`, with no boundedness condition on `K`.

`totalMap_naturality` and `totalIso_naturality` prove naturality in the bicomplex. Naturality in the functor, announced in the module docstring, is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/MapTotalComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 16 are kept. The 3 left out are not needed by the results for which the extract is made: `HomologicalComplex₂.TotalMap.totalIsoOfIsIso_hom_eq_totalMap`, `HomologicalComplex₂.TotalMap.totalIso_hom_eq_totalMap`, `HomologicalComplex₂.TotalMap.totalMap_naturality_functor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
