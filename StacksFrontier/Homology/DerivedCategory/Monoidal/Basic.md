# The symmetric monoidal derived category of modules

Module `StacksFrontier.Homology.DerivedCategory.Monoidal.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory` (Tag 0FNQ): for modules over a commutative ring R, with ring and modules in the same universe, the standard derived category admits a symmetric monoidal structure with tensor naturally isomorphic to the canonical derived tensor product. The theorem supplies the structures as existential data and identifies the braiding with the canonical Koszul symmetry. The associator is compared with the ordinary total-tensor associator on triples of K-flat complexes when the two intermediate products are also supplied to be K-flat. The unit is R in degree zero; the left unitor is the braiding followed by the right unitor.

`isKoszulSwap_unique`: a map of total tensor products `K ⊗ L ⟶ L ⊗ K` satisfying the Koszul formula, swapping homogeneous factors with sign (−1) raised to the product of their degrees, is unique. `braiding_comparison`: on a pair of K-flat complexes, the derived braiding corresponds under the comparison isomorphisms to the Koszul braiding of complexes.

The coherence laws are proved by transporting those of complexes along K-flat representatives of objects of the derived category.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FNQ](https://stacks.math.columbia.edu/tag/0FNQ) | `derivedCategory_symmetricMonoidalCategory` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/DerivedCategory/Monoidal/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 51 declarations of the source file 50 are kept. The 1 left out are not needed by the results for which the extract is made: `DerivedCategory.Invertible.rightUnitor_inv_comp_associator`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
