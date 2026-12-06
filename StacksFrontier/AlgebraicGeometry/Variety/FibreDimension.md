# Lower bounds for dimensions of fibres

Module `StacksFrontier.AlgebraicGeometry.Variety.FibreDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X → Y` be a morphism over a field k, with both X and Y locally of finite type over k. The local dimensions below are `stacksTopologicalKrullDimAt`, not dimensions of stalk rings. For X irreducible, `topologicalKrullDim_le_fiber_add_imageClosure` bounds dim X by the dimension of the closure of f(X) plus the local dimension of the fibre at any x. The proof computes the generic fibre dimension by transcendence degrees and compares it with the other fibres using the fibre-dimension locus. The image closure is given its reduced closed subscheme.

Without assuming X irreducible, `topologicalKrullDimAt_le_fiber_add_topologicalKrullDimAt_target` bounds the local dimension of X at x by the local dimension of its fibre plus the local dimension of Y at f(x). The proof applies the irreducible bound to each irreducible component of X through x, with its reduced structure, whose fibre embeds in the fibre of f and whose image closure lies in an irreducible component of Y through f(x). These are inequalities, not a fibre-dimension equality at arbitrary points.

The file also proves `isGenericPoint_asFiber_of_isGenericPoint`: for any morphism f, the generic point of an irreducible source is the generic point of the fibre through it. The module docstring also announces that the locus where the lower bound is attained is dense open, upper bounds over points of the image closure whose local ring has dimension at least one, and the exact dimension of the generic fibre as a separate result; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0B2L](https://stacks.math.columbia.edu/tag/0B2L) | `topologicalKrullDim_le_fiber_add_imageClosure` | part (2a): dim_x(X_{f(x)}) ≥ d |
| [0B2L](https://stacks.math.columbia.edu/tag/0B2L) | `topologicalKrullDimAt_le_fiber_add_topologicalKrullDimAt_target` | part (3): dim_x(X_y) ≥ dim_x(X) - dim_y(Y) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 10.6.1 | `topologicalKrullDim_le_fiber_add_imageClosure` | (iii), special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/FibreDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 10 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_lift_reduction_imageClosure`, `AlgebraicGeometry.fiberDimensionAt_comp_isHomeomorph`, `AlgebraicGeometry.isGenericPoint_reductionι`, `AlgebraicGeometry.isNoetherianRing_stalk_of_locallyOfFiniteType`, `AlgebraicGeometry.isOpen_and_dense_setOf_topologicalKrullDimAt_fiber_eq`, `AlgebraicGeometry.topologicalKrullDimAt_fiber_add_one_le_of_one_le_ringKrullDim_imageClosure`, `AlgebraicGeometry.topologicalKrullDimAt_fiber_eq_of_ringKrullDim_imageClosure_eq_one`, `AlgebraicGeometry.topologicalKrullDimAt_fiber_reduction_genericPoint`, `AlgebraicGeometry.topologicalKrullDim_fiber_genericPoint_eq_imageClosure_sub`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
