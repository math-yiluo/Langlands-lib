# Flat

Module `StacksFrontier.RingTheory.WeaklyEtale.Flat`.

For `B`-modules `N` and `P`, the module `N ⊗[A] P` is a `(B ⊗[A] B)`-module via
`(b₁ ⊗ b₂) • (n ⊗ p) = (b₁ • n) ⊗ (b₂ • p)`, and there is a natural isomorphism
`(N ⊗[A] P) ⊗[B ⊗[A] B] B ≃ N ⊗[B] P`.

## Selected declarations

- `Stacks.WeaklyEtale.Flat.qmap_tmul` (theorem)
- `Stacks.WeaklyEtale.Flat.actAlg` (definition)
- `Stacks.WeaklyEtale.Flat.smul_tmul_tmul_one` (theorem)
- `Stacks.WeaklyEtale.Flat.lTensorBB` (definition)
- `Stacks.WeaklyEtale.Flat.psiOuter` (definition)
- `Stacks.WeaklyEtale.Flat.psiAdd` (definition)
- `Stacks.WeaklyEtale.Flat.actPAlg` (definition)
- `Stacks.WeaklyEtale.Flat.actNAlg` (definition)
- `Stacks.WeaklyEtale.Flat.moduleBB` (definition)
- `Stacks.WeaklyEtale.Flat.phiAdd` (definition)
- `Stacks.WeaklyEtale.Flat.moduleBB_smul_tmul` (theorem)
- `Stacks.WeaklyEtale.Flat.phiInner` (definition)
- `Stacks.WeaklyEtale.Flat.psiAdd_phiAdd` (theorem)
- `Stacks.WeaklyEtale.Flat.phiAdd_tmul` (theorem)

## Local dependencies

- `StacksFrontier.RingTheory.WeaklyEtale.Basic`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/RingTheory/WeaklyEtale/Flat.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
