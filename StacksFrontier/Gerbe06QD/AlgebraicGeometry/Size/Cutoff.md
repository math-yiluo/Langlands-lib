# Cutoff

Module `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Size.Cutoff`.

For a set `S₀` of schemes, Stacks 000J chooses a limit ordinal `α` such that the full
subcategory `Sch_α ⊆ Sch` of schemes lying in `V_α` contains `S₀`, is closed under passing to
any scheme of size at most `Bound(size S)` for `S ∈ Sch_α`, and computes countable limits and
colimits as they are computed in `Sch`. Stacks 000R lists further constructions under which
`Sch_α` is closed.

This companion imports `StacksFrontier.AlgebraicGeometry.Size.Cutoff` and provides additional results for the gerbe comparison. The existing declarations remain in their original module.

## Selected declarations

- `AlgebraicGeometry.Scheme.size_lt_of_mono_quasiCompact` (theorem)
- `AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact` (theorem)
- `AlgebraicGeometry.Scheme.size_Spec_lt_of_isLocalization` (theorem)
- `AlgebraicGeometry.Scheme.size_lt_of_le_stacksBound` (theorem)
- `AlgebraicGeometry.Scheme.size_Spec_lt_of_mk_le_max` (theorem)
- `AlgebraicGeometry.Scheme.size_sigmaObj_lt` (theorem)
- `AlgebraicGeometry.Scheme.size_lt_of_isClosedImmersion` (theorem)
- `AlgebraicGeometry.Scheme.size_Spec_lt_of_subring` (theorem)
- `AlgebraicGeometry.exists_size_cutoff` (theorem)
- `AlgebraicGeometry.quasiCompact_fromSpecResidueField` (theorem)
- `AlgebraicGeometry.Scheme.size_lt_of_mono_locallyOfFinitePresentation` (theorem)
- `AlgebraicGeometry.Scheme.size_lt_of_locallyOfFiniteType_of_affineCover` (theorem)
- `AlgebraicGeometry.Scheme.size_Spec` (theorem)
- `AlgebraicGeometry.Scheme.size_lt_of_isOpenImmersion` (theorem)

## Local dependencies

- `StacksFrontier.AlgebraicGeometry.Size.Cutoff`
- `StacksFrontier.AlgebraicGeometry.Size.FiniteType`
- `StacksFrontier.AlgebraicGeometry.Size.Monomorphism`
- `StacksFrontier.AlgebraicGeometry.Size.Pullback`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Size.Affine`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Size.Basic`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Size.OpenCover`
- `StacksFrontier.SetTheory.Cardinal.SizeBound`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Size/Cutoff.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
