# Brown representability and exact right adjoints

Module `StacksFrontier.CategoryTheory.Triangulated.BrownRepresentability`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a triangulated category `D` with coproducts in its morphism universe, let the `E i` be compact in that universe and suppose that an object right orthogonal to every `(E i)⟦n⟧` is zero. `exists_iso_preadditiveYoneda_of_compactlyGenerated` represents a cohomological `H : Dᵒᵖ ⥤ AddCommGrpCat` taking those coproducts to products as `Hom_D(-, X)`. It applies the weak Brown criterion to all shifts of the generators: compactness gives a finite-support decomposition of maps to coproducts and thus the required factorization.

`exists_isTriangulated_rightAdjoint_of_compactlyGenerated` applies representability to `Hom(F(-), Y)` for an exact, coproduct-preserving `F` into a pretriangulated category with the same morphism universe. The representing objects assemble into a right adjoint with a shift structure making the adjunction triangulated. `exists_isTriangulated_rightAdjoint_of_generating_of_factorsThroughSigma` instead assumes a family with a nonzero map into each nonzero object and the following countable factorization: every map `E i ⟶ ∐ n, X n` factors through a sum of the `E (j n)` followed by a sum of component maps to the `X n`. The second variant uses coproducts in the maximum of the index and morphism universes.

References: Stacks Tags [0A8F](https://stacks.math.columbia.edu/tag/0A8F), [0A8G](https://stacks.math.columbia.edu/tag/0A8G), and [0GYH](https://stacks.math.columbia.edu/tag/0GYH).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0A8F](https://stacks.math.columbia.edu/tag/0A8F) | `exists_iso_preadditiveYoneda_of_compactlyGenerated` |  |
| [0A8G](https://stacks.math.columbia.edu/tag/0A8G) | `exists_isTriangulated_rightAdjoint_of_compactlyGenerated` |  |
| [0GYH](https://stacks.math.columbia.edu/tag/0GYH) | `exists_isTriangulated_rightAdjoint_of_generating_of_factorsThroughSigma` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 2.2.13.1 | `exists_isTriangulated_rightAdjoint_of_isLeftAdjoint` | special case |
| SGA | 4½ Etat_0 2.6.7 | `exists_isTriangulated_rightAdjoint_of_isLeftAdjoint` | partial |
| SGA | 4 XVII 2.2.13.1 | `exists_isTriangulated_rightAdjoint_of_compactlyGenerated` | Triangulated case |
| SGA | 2 IV 1.2 | `preservesLimitsOfSize_preadditiveYoneda_obj` | Forward implication |
| SGA | 4 XVII 2.2.13.1 | `rightAdjointObjIsDefined_of_generating_of_factorsThroughSigma` | special case |
| SGA | 4½ Etat_0 2.6.7 | `rightAdjointObjIsDefined_of_generating_of_factorsThroughSigma` | partial |
| SGA | 4 XVII 2.2.13.1 | `exists_isTriangulated_rightAdjoint_of_generating_of_factorsThroughSigma` | Triangulated case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/BrownRepresentability.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 7 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
