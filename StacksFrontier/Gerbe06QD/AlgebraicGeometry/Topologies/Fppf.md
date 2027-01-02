# Fppf

Module `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Topologies.Fppf`.

A *standard fppf covering* of an affine scheme is a finite family of flat, finitely
presented morphisms from affine schemes whose images cover the target.

This companion imports `StacksFrontier.AlgebraicGeometry.Topologies.Fppf` and provides additional results for the gerbe comparison. The existing declarations remain in their original module.

## Selected declarations

- `AlgebraicGeometry.BigAffineFppf` (definition)
- `AlgebraicGeometry.BigAffineFppf.IsCovering` (definition)
- `AlgebraicGeometry.BigAffineFppf.mem_precoverage_iff` (theorem)
- `AlgebraicGeometry.BigFppfSite.card_le_of_isCovering` (theorem)
- `AlgebraicGeometry.BigAffineFppf.IsStandardFppfCovering` (definition)
- `AlgebraicGeometry.BigFppfSite.isFppfCovering_of_isCovering` (theorem)
- `AlgebraicGeometry.BigAffineFppf.isAffine_toScheme_obj` (theorem)
- `AlgebraicGeometry.BigFppfSite.initialCoverings_fppf` (theorem)
- `AlgebraicGeometry.BigFppfSite.isSite` (theorem)
- `AlgebraicGeometry.siteObject` (definition)
- `AlgebraicGeometry.BigFppfOver.IsCovering` (definition)
- `AlgebraicGeometry.BigAffineFppf.topology` (definition)
- `AlgebraicGeometry.IsAffineOver` (definition)
- `AlgebraicGeometry.BigAffineFppf.inclusion` (definition)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.AlgebraicGeometry.Morphisms.FlatPoint`
- `StacksFrontier.AlgebraicGeometry.Topologies.Fppf`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Morphisms.FinitePresentationPoint`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Size.Cutoff`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Topologies.Etale`
- `StacksFrontier.Gerbe06QD.CategoryTheory.Sites.Pretopology.SmallSubsite`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Topologies/Fppf.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
