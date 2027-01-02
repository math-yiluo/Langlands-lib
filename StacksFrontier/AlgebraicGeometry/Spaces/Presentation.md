# Presentation

Module `StacksFrontier.AlgebraicGeometry.Spaces.Presentation`.

The two ingredients are that `f` is surjective as a map of sheaves — the base change of `f`
along any section of `F` is a surjective étale morphism of schemes, hence generates a covering
sieve, along which the section lifts — and that `h_R` realises the kernel pair of `f`
pointwise, which is immediate from the Yoneda lemma. The universal property is then
`CategoryTheory.Sheaf.nonempty_isColimitCoforkOfKernelPair`.

## Selected declarations

- `AlgebraicGeometry.Space.schemeCutoff_hasTerminal` (theorem)
- `AlgebraicGeometry.isLocallySurjective_of_surjective_etale` (theorem)
- `AlgebraicGeometry.isAlgebraicSpace_of_iso` (theorem)
- `AlgebraicGeometry.Space.schemeCutoff_hasPullbacks` (theorem)
- `AlgebraicGeometry.isAlgebraicSpace_of_surjective_etale_atlas_of_isAlgebraicSpace_quotient` (theorem)
- `AlgebraicGeometry.BigFppfSite.generate_singleton_mem_topology` (theorem)
- `AlgebraicGeometry.existsUnique_desc_of_surjective_etale_atlas` (theorem)
- `AlgebraicGeometry.Space.schemeCutoff_isClosedUnderLimitsOfShape_empty` (theorem)
- `AlgebraicGeometry.Space.singleton_mem_bigFppf_topology` (theorem)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Coverings`
- `StacksFrontier.CategoryTheory.Sites.KernelPairCoequalizer`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Spaces.Category`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Topologies.Fppf.FibreProducts`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Topologies.Fppf.Subcanonical`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Spaces/Presentation.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
