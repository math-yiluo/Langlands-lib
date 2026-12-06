# Descending a uniform fibre-dimension bound

Module `StacksFrontier.AlgebraicGeometry.Limits.FibreDimensionBound`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be a morphism of cofiltered inverse systems of schemes, indexed by a category essentially small in the scheme universe. Assume the stages Sᵢ are quasi-compact and quasi-separated, their transitions are affine, each fᵢ : Xᵢ → Sᵢ is of finite type, and for every transition i → j the canonical map Xᵢ → Xⱼ ×_{Sⱼ} Sᵢ is a closed immersion. Given limiting cones and a natural number d bounding the topological Krull dimensions of all fibres of the induced limit morphism, `exists_forall_topologicalKrullDim_fiber_le_of_isLimit_of_essentiallySmall` gives one stage i at which all fibres of fᵢ have dimension at most d.

In a small model of the index, if every stage fails the bound, the closed nonempty loci of points of excessive local fibre dimension are compatible under transitions, so a point of the source limit projects into them all. Over the residue field of its image on the base limit, the fibre is a limit of finite-type schemes with closed-immersion transitions. Noetherian stabilization makes a projection of this fibre limit an isomorphism, contradicting the dimension bound by the local fibre-dimension comparison under field base change. Equivalence with the small model transports the limiting cones and conclusion. The theorem is a uniform bound over the whole base at one stage, not just descent at a chosen point. The counterexample showing that the smallness hypothesis cannot be dropped, announced in the module docstring, is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05M5](https://stacks.math.columbia.edu/tag/05M5) | `exists_forall_topologicalKrullDim_fiber_le_of_isLimit_of_essentiallySmall` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/FibreDimensionBound.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 66 declarations of the source file 18 are kept. The 48 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
