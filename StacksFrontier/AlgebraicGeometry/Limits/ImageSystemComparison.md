# Eventual comparison of systems of scheme-theoretic images

Module `StacksFrontier.AlgebraicGeometry.Limits.ImageSystemComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finally small directed preorder and the given limit situation, let p : X → S to the limit scheme be quasi-compact, quasi-separated and locally of finite type. Two good diagrams for p give stagewise image systems. The theorem `exists_eventual_iso_imageSystem` gives a common tail on which they are isomorphic via morphisms of systems inducing the identity of X. The proof descends the identity in both directions and passes farther along the system until both composites agree with `MorphismAt.id`, by eventual uniqueness. The operations `MorphismAt.restrict`, `MorphismAt.id` and `MorphismAt.comp` implement those moves.

For chosen descents of the identities of X and Y and two descents of a map `f : X → Y`, all on a common tail, `eventually_natural_imageSystem_comparison` shows their comparison square commutes past a common stage. The two composites both induce f, so eventual equality applies. For naturality, the finiteness conditions are imposed on the source structure map, and the identity descents need not be given as isomorphisms. The conclusions are on a tail, not necessarily on the original diagram.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0CNS](https://stacks.math.columbia.edu/tag/0CNS) | `exists_eventual_iso_imageSystem` | eventual isomorphism |
| [0CNS](https://stacks.math.columbia.edu/tag/0CNS) | `eventually_natural_imageSystem_comparison` | naturality |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/ImageSystemComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
