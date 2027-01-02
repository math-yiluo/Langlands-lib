# Etale

Module `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Topologies.Etale`.

The size-bounded variant `AlgebraicGeometry.BigEtaleSite`, used throughout the library, is the
following. A big étale site is obtained by choosing a size cutoff for a full subcategory of schemes
and then choosing, among the étale covering families in that subcategory, a bounded
collection of coverings satisfying the site axioms. The initial sets of schemes and
coverings are retained as part of the data.

This companion imports `StacksFrontier.AlgebraicGeometry.Topologies.Etale` and provides additional results for the gerbe comparison. The existing declarations remain in their original module.

## Selected declarations

- `AlgebraicGeometry.BigEtaleSite.IsCovering.mk_le` (theorem)
- `AlgebraicGeometry.StacksBigEtaleSite.generate_mem_topology` (theorem)
- `AlgebraicGeometry.StacksBigEtaleSite.precoverage` (definition)
- `AlgebraicGeometry.BigEtaleSite.inclusion` (definition)
- `AlgebraicGeometry.BigEtaleSite.precoverage` (definition)
- `AlgebraicGeometry.BigEtaleSite.IsCovering` (definition)
- `AlgebraicGeometry.IsEtaleCoveringIn` (definition)
- `AlgebraicGeometry.BigEtaleSite.IsCovering.etale` (theorem)
- `AlgebraicGeometry.StacksBigEtaleSite` (inductive)
- `AlgebraicGeometry.BigEtaleSite` (inductive)
- `AlgebraicGeometry.BigEtaleSite.Contains` (definition)
- `AlgebraicGeometry.BigEtaleSite.obj` (definition)
- `AlgebraicGeometry.BigEtaleSite.mem_precoverage_iff` (theorem)
- `AlgebraicGeometry.StacksBigEtaleSite.topology` (definition)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.AlgebraicGeometry.Topologies.Etale`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Size.Cutoff`
- `StacksFrontier.Gerbe06QD.CategoryTheory.Sites.Pretopology.SmallSubsite`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Topologies/Etale.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
