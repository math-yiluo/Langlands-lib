# The derived tensor bifunctor and its associator

Module `StacksFrontier.Homology.Tor.DerivedTensor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring R, the file constructs the derived tensor product as a bifunctor on D(R). It is exact in each variable and has a natural right unit, Koszul symmetry, and a natural associator.

In `CochainComplex.DerivedTensor`, `DerivedTensorProduct` packages the bifunctor, its comparison with the ordinary tensor total of two K-flat cochain complexes, naturality of that comparison, exactness in each variable and the right unitor at R concentrated in degree zero. `canonicalSymmetricDerivedTensorProduct` constructs a `SymmetricDerivedTensorProduct`: such a product together with a `KoszulBraiding`. Its symmetry is natural in both arguments and on K-flat representatives is a swap satisfying `IsKoszulSwap`, with the ordinary braiding multiplied by the sign (−1) to the power pq on the summand in degrees p and q.

For any `DerivedTensorProduct`, `derivedAssociator` identifies the two bracketings of the triple derived tensor product as trifunctors. The component is `derivedAssociatorIso`. The theorems `derivedAssociatorIso_naturality` and `derivedAssociatorIso_comparison` give naturality and identify the component on three K-flat representatives with the ordinary total-complex associator through the comparisons. `derivedTensorProduct_associator` gives the existential statement for the canonical product.

The construction descends the total tensor product to the homotopy category and localizes in both variables on K-flat objects, whose localization is described by `kFlatHomotopyQ_isLocalization`. Exactness descends from tensoring on the homotopy category and transfers to the other variable by symmetry, while the associator descends from the ordinary associator by full faithfulness of precomposition in three variables.

The canonical product and these unit, symmetry and associativity constructions use modules in the ring's universe. The library's `DerivedTensorProductGeneral` interface allows a larger module universe and uses `moduleTensor` and `tensorComplex` for the comparison, with exactness in both variables. `DerivedTensorProduct.toGeneral` gives this interface at the ring universe.

The module docstring also announces the endofunctor `- ⊗ᴸ M` with its shift compatibility, exactness and computation by K-flat resolutions, and the preservation of quasi-isomorphisms by tensoring with K-flat complexes; none of these is declared in this file.

Tag 0BYI labels the symmetric construction and Tag 0BYJ the existential associator. The file also cites Tag 064L and Tag 064M. The table of references below lists SGA 4 XVII 1.1.10 for the tensor total.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BYI](https://stacks.math.columbia.edu/tag/0BYI) | `canonicalSymmetricDerivedTensorProduct` |  |
| [0BYJ](https://stacks.math.columbia.edu/tag/0BYJ) | `derivedTensorProduct_associator` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.1.10 | `tensorComplex` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Tor/DerivedTensor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 106 declarations of the source file 100 are kept. The 6 left out are not needed by the results for which the extract is made: `CochainComplex.DerivedTensor.IsKFlat`, `CochainComplex.DerivedTensor.derivedTensorProductCommIso`, `CochainComplex.DerivedTensor.derivedTensorProductKoszulBraiding`, `CochainComplex.DerivedTensor.derivedTensorProductRightUnitorIso`, `CochainComplex.DerivedTensor.homotopyCategoryTensor`, `CochainComplex.DerivedTensor.homotopyCategoryTensorLifting`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
