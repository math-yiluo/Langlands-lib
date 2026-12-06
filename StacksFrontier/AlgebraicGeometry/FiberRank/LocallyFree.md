# Equivalent criteria for finite local freeness

Module `StacksFrontier.AlgebraicGeometry.FiberRank.LocallyFree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of modules F on a scheme X, `flat_finitePresentation_locallyFree_fiberRank_tfae` proves the equivalence of the following conditions, without a separate quasi-coherence assumption:

1. Flat and of finite presentation.
2. Of finite presentation with free stalks.
3. Locally free (Mathlib's `SheafOfModules.IsLocallyFree`) and of finite type.
4. Finite locally free.
5. Of finite type, with free stalks and locally constant fibre rank.

The implications other than (5) ⟹ (4) are imported. That one is `isFiniteLocallyFree_of_free_stalk_of_isLocallyConstant`, obtained from its pointwise form `pointwise_isFiniteLocallyFree_of_free_stalk_of_isLocallyConstant`: lift a basis of the stalk at x to finitely many sections; after shrinking, their germs still generate every stalk because F is of finite type, and their number equals the rank of each free stalk because the fibre rank is locally constant.

The trivialization step is `nonempty_over_iso_free_of_span_germs`: if the germs of finitely many sections over U generate the stalk at every point of U and their number is the rank of each of those stalks, then F over U is isomorphic to the free module on them. It needs neither freeness of the stalks nor finite type: over a commutative ring a generating family whose cardinality is the rank is linearly independent, which makes taking combinations injective on sections, while generation makes it locally surjective.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05P2](https://stacks.math.columbia.edu/tag/05P2) | `flat_finitePresentation_locallyFree_fiberRank_tfae` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 7.3.4 | `flat_finitePresentation_locallyFree_fiberRank_tfae` |  |
| EGA | 0 5.4.1 | `flat_finitePresentation_locallyFree_fiberRank_tfae` | partial, special case |
| EGA | IV 19.7.4 | `flat_finitePresentation_locallyFree_fiberRank_tfae` | more general |
| EGA | IV 2.1.12 | `flat_finitePresentation_locallyFree_fiberRank_tfae` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiberRank/LocallyFree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
