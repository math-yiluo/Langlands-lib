# Basic

Module `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Spaces.Basic`.

An *algebraic space* over a scheme `S` contained in a big fppf site `B` is a presheaf of
sets on the big fppf site of `S` which is a sheaf, has representable diagonal, and admits a
surjective étale morphism from a representable presheaf.

This companion imports `StacksFrontier.AlgebraicGeometry.Spaces.Basic` and provides additional results for the gerbe comparison. The existing declarations remain in their original module.

## Selected declarations

- `AlgebraicGeometry.isZariskiLocalAtTarget_isAffineHom` (theorem)
- `AlgebraicGeometry.isSheaf_prod_self` (theorem)
- `AlgebraicGeometry.etale_respectsIso` (theorem)
- `AlgebraicGeometry.subfunctor_eqToHom_ι` (theorem)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.AlgebraicGeometry.Spaces.Basic`
- `StacksFrontier.Gerbe06QD.AlgebraicGeometry.Topologies.Fppf`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Spaces/Basic.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 73 · sga "3 XIX 5.13" "Reduction step" — `public theorem isZariskiLocalAtTarget_isAffineHom :`
