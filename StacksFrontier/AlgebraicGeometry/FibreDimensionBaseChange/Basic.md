# Local fibre dimension under base change

Module `StacksFrontier.AlgebraicGeometry.FibreDimensionBaseChange.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For f : X ⟶ S locally of finite type and a pullback square with g : S' ⟶ S, g' : X' ⟶ X and f' : X' ⟶ S', `topologicalKrullDimAt_fiber_eq_of_isPullback` shows that the fibre of f' through a point x' has the same dimension at x' as the fibre of f through g' x' has at g' x'. The dimension of a scheme at a point is `stacksTopologicalKrullDimAt`, the local Krull dimension of the underlying space, and the fibre through x is `f.fiber (f x)` at the point `f.asFiber x`.

The fibre of f' over y' = f' x' is the fibre of f over g y' base changed along the residue field extension κ(g y') ⟶ κ(y') (the imported `isPullback_fiberToSpecResidueField_of_isPullback`). Base change of a scheme locally of finite type over a field k along a field extension K does not change local dimension: an affine open cover reduces this to Spec (A ⊗[k] K) over Spec A with A of finite type over k, where the imported `Algebra.IsPushout.localKrullDim_comap_eq` applies.

Supporting results: `topologicalKrullDimAt_eq_of_isIso` says that local dimension is invariant under an isomorphism of schemes; `topologicalKrullDimAt_fiber_eq_preimage` and `topologicalKrullDimAt_fiber_asFiber_eq_preimage` read the local dimension of a scheme-theoretic fibre on the set-theoretic fibre f ⁻¹' {y}; `topologicalKrullDimAt_preimage_congr` compares two descriptions of the same set-theoretic fibre.

The inequalities for closed immersions into the base change and for inducing maps announced in the module docstring are not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [02FY](https://stacks.math.columbia.edu/tag/02FY) | `topologicalKrullDimAt_fiber_eq_of_isPullback` | part (1) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FibreDimensionBaseChange/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 11 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.topologicalKrullDimAt_fiber_le_of_isClosedImmersion_lift`, `AlgebraicGeometry.topologicalKrullDimAt_fiber_le_of_isInducing`, `Topology.IsInducing.topologicalKrullDimAt_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
