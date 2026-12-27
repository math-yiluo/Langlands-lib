# Ellipticity and the invariant cocharacter kernel

This file derives the lifting condition in `PairTateSquare` when the
pair \(T_{\rm sc}\to V\) in the resolution is isomorphic over the base
field to the corresponding pair for an elliptic `EndoscopicTorus`.
Only the two isomorphisms and their commuting square are used. For an
`EndoscopicTorus.Alignment` these are `sc`, `quotient` and `commutes`.
The geometric input is the ellipticity condition of `EndoscopicPair`,
namely anisotropy of the fixed torus \(U_{\rm sc}\).

## Proof

For a morphism of tori, `TorusClass.exists_rational_kernel` descends
a Galois-fixed geometric cocharacter in its kernel. The descent uses
surjectivity of base change onto invariants in `galoisInvariantLattices`.
The descended cocharacter still maps to zero by compatibility with
composition and injectivity of base change on the target.

`Elliptic.kernel_zero` applies `factor_fixed_of_quotient_zero` from
`SpecialTorusProof` to factor a rational cocharacter in the kernel
through \(U_{\rm sc}\). Every map from the split multiplicative group
to this anisotropic torus vanishes. `Elliptic.fixed_kernel_zero`
transports this argument along the two isomorphisms after descent and
then returns to geometric cocharacters.

In `Elliptic.latticeSquare` the lift can therefore be zero with
multiplier one. The two integral cokernel presentations and their
compatibility with `RelativeCentre.difference` are hypotheses.
