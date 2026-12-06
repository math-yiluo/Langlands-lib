# A finite locally free cover for a finite morphism

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.FiniteCover`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : Y → X be finite with X affine. `exists_finiteLocallyFree_cover_closedImmersion` (Tag 03HW) constructs a surjective finite locally free g : X′ → X. The projection Y ×_X X′ → Y is also surjective finite locally free. Over X′ the base-changed scheme embeds as a closed subscheme of a finite locally free scheme Z′ → X′, and finitely many closed sections of Z′ → X′ cover the underlying set of Z′.

The proof chooses generators of the finite algebra of Y over the ring of X and monic relations for them. It extends the base so that the relations split, and uses the algebra obtained by imposing one monic relation in each variable separately as the ambient finite free algebra. The finite freeness of that quotient is proved by induction, removing one variable as a univariate monic quotient. Roots of the split relations give the sections, and primality shows that every point lies on one of them.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03HW](https://stacks.math.columbia.edu/tag/03HW) | `exists_finiteLocallyFree_cover_closedImmersion` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 10.3.1.2 | `finite_free_monicRelationQuotient` | more general |
| EGA | 0 22.4.1 | `finite_free_monicRelationQuotient` | (i) |
| SGA | 3 XXIV 6.2 | `finite_free_monicRelationQuotient` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFree/FiniteCover.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
