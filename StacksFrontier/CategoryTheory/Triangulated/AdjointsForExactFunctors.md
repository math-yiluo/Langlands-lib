# Equivalence from a fully faithful exact left adjoint

Module `StacksFrontier.CategoryTheory.Triangulated.AdjointsForExactFunctors`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isEquivalence_of_fullyFaithful_of_adjunction_of_ker_eq_zero` applies to exact functors F : D ⥤ D' and G : D' ⥤ D of pretriangulated categories with F ⊣ G, F fully faithful, and `IsZero (G.obj X) → IsZero X` for every X. The categories are preadditive with zero objects and additive integer shifts; the functors have shift structures (`CommShift ℤ`) and preserve distinguished triangles. The conclusion is `F.IsEquivalence`.

The unit is invertible by full faithfulness, so applying G to the counit gives an isomorphism by the triangle identity. The cone of the counit is therefore killed by G; by the kernel hypothesis it vanishes. Thus the counit is invertible and F is essentially surjective.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09J1](https://stacks.math.columbia.edu/tag/09J1) | `isEquivalence_of_fullyFaithful_of_adjunction_of_ker_eq_zero` |  |
| [0A8D](https://stacks.math.columbia.edu/tag/0A8D) | `CategoryTheory.Adjunction.rightAdjointCommShift` | the commutation of the right adjoint with the shift |
| [0A8D](https://stacks.math.columbia.edu/tag/0A8D) | `CategoryTheory.Adjunction.right_adjoint_additive` | additivity of the right adjoint |
| [0A8D](https://stacks.math.columbia.edu/tag/0A8D) | `CategoryTheory.Adjunction.isTriangulated_rightAdjoint` | the right adjoint preserves distinguished triangles |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 2.2.13.1 | `CategoryTheory.Adjunction.right_adjoint_additive` | special case |
| SGA | 4½ Etat_0 2.6.7 | `CategoryTheory.Adjunction.isTriangulated_rightAdjoint` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Triangulated/AdjointsForExactFunctors.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
