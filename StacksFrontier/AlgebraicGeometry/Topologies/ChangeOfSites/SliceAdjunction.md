# Slice Adjunction

Module `StacksFrontier.AlgebraicGeometry.Topologies.ChangeOfSites.SliceAdjunction`.

The source's functor `u` is `CategoryTheory.Over.map f` and its functor `v` is
`CategoryTheory.Over.pullback f`, the latter sending `U ⟶ S` to the chosen fibre product
`U ×_S T ⟶ T`.

## Selected declarations

- `AlgebraicGeometry.schemeCutoff_hasPullbacks` (theorem)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.AlgebraicGeometry.Topologies.Smooth.BigSite`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Size.Cutoff`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Topologies.Fppf.FibreProducts`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Topologies/ChangeOfSites/SliceAdjunction.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 69 · add_to_stacks 04HC "continuous_right_adjoint" CategoryTheory.Over.mapPullbackAdj
- Line 70 · add_to_stacks 04HC "continuous_right_adjoint"   CategoryTheory.GrothendieckTopology.instIsContinuousOverPullbackOver
- Line 73 · add_to_stacks 04HC "cocontinuity"   CategoryTheory.GrothendieckTopology.instIsCocontinuousOverMapOver
