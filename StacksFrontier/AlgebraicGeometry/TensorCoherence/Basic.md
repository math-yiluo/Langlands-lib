# Coherence of tensor products of module sheaves

Module `StacksFrontier.AlgebraicGeometry.TensorCoherence.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ringed space and an open `U`, `TensorOver.tensorOverIso` identifies the tensor of the restrictions with the restriction of the sheaf tensor. The presheaf comparison is objectwise, and the sheafification unit remains locally bijective on the slice. `TensorOver.tensorOverIsoOfTrivial` reduces to the other factor if one restriction is trivial; `TensorOver.isCoherent_tensorSheaf_of_isLocallyTrivial` then glues coherence from a trivializing cover.

`TensorOver.isFiniteType_pullback_of_generatingSections` supplies the finite-type pullback argument for the cokernel criterion `TensorOver.isCoherentOn_of_cokernel`. The former works on a ringed site with finite wide pullbacks, binary products, and the sheafification hypotheses: in a short exact sequence with a finite-type kernel, pulling the epimorphism back along a map from a sheaf with finitely many generating sections gives a finite-type object.

With `G` coherent and `F|_U` finitely presented, `TensorOver.isCoherentOn_tensorSheaf_of_presentation` gives coherence of `G ⊗ F` on `U`: tensoring the presentation preserves the cokernel and produces finite sums of the restricted coherent factor. Gluing yields `tensorSheaf_isCoherent_of_isFinitePresentation`; `tensorSheaf_isCoherent` applies to two coherent sheaves. `isCoherent_tensorSheaf_of_isInvertible` uses local triviality for the invertible factor on a scheme. `TensorOver.isCoherent_iff` compares the two coherence predicates used in these statements. The module docstring also announces coherence of twists of a coherent sheaf by invertible sheaves, which is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CE](https://stacks.math.columbia.edu/tag/01CE) | `tensorSheaf_isCoherent_of_isFinitePresentation` | tensor_finite_presentation_coherent |
| [01CE](https://stacks.math.columbia.edu/tag/01CE) | `tensorSheaf_isCoherent` | tensor_coherent |
| [01Y2](https://stacks.math.columbia.edu/tag/01Y2) | `tensorSheaf_isCoherent` | tensor product |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.3.5 | `tensorSheaf_isCoherent` | tensor product |
| EGA | I 9.1.1 | `tensorSheaf_isCoherent` | coherent tensor |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TensorCoherence/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 35 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.twistedSheaf_isCoherent`, `Stacks.SheafOfModules.TensorOver.RU_eq`, `Stacks.SheafOfModules.TensorOver.ov_eq`, `Stacks.SheafOfModules.TensorOver.resP_obj_val`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
