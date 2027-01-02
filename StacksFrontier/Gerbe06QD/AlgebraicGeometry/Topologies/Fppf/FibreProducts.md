# Fibre Products

Module `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Topologies.Fppf.FibreProducts`.

Schemes of size below a cardinal cutoff are closed under fibre products, so every category
of size-bounded schemes admits fibre products and its inclusion into schemes creates them.
Consequently, for a big fppf site `B` containing a scheme `S`, the underlying category of
`B`, the big fppf category over `S`, and its affine full subcategory all admit fibre
products, and their canonical functors to schemes preserve them.  The object `S / S` is
final in the slice.

This companion imports `StacksFrontier.AlgebraicGeometry.Topologies.Fppf.FibreProducts` and provides additional results for the gerbe comparison. The existing declarations remain in their original module.

## Selected declarations

- `AlgebraicGeometry.BigFppfSite.hasPullbacks_schemes` (theorem)
- `AlgebraicGeometry.hasPullbacks_bigFppfOver` (theorem)
- `AlgebraicGeometry.preservesPullbacks_bigFppfOverToScheme` (theorem)
- `AlgebraicGeometry.hasPullbacks_bigAffineFppf` (theorem)
- `AlgebraicGeometry.preservesPullbacks_bigAffineFppfToScheme` (theorem)
- `AlgebraicGeometry.isTerminal_mkId_bigFppfOver` (definition)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.AlgebraicGeometry.Topologies.Fppf.FibreProducts`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Size.Cutoff`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Topologies.Fppf`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Topologies/Fppf/FibreProducts.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
