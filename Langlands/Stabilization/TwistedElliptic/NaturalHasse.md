# Natural Hasse pairings for connected reductive groups

Over a fixed number field \(F\), `HasseCharacters.reductive` chooses for
each connected reductive group \(G\) a pointed bijection \(P_G\) from
its Hasse kernel to the complex characters of `Singular.DualCentreSha`
of \(G\). For every \(F\)-homomorphism \(i:I\to G\), `naturality` gives
\[
 P_G(i_*a)(b)=P_I(a)(i^*b),
\]
where \(i^*\) is `Singular.dualCentreShaMap`. The same choices work in
all diagrams. `reductive_torus` identifies the restriction to tori with
`HasseCharacters.torus` from `CoherentTorus`. `unique_extension` proves
uniqueness **given these torus pairings**. It leaves open whether the
torus choices themselves are unique.

## Construction and proof

For a group with simply connected derived subgroup, pull the torus
pairing back along a cocenter quotient using `ofCocenter`. Any map to a
torus factors through that quotient, so torus naturality gives adjunction
for every such map. For a morphism between two groups of this kind,
postcompose with the target cocenter quotient. Its pullback on
dual-centre localization kernels is surjective. Cancellation proves
`viaCocenter_natural`.

For general groups descend these pairings along chosen \(z\)-extensions.
`zExtensionMorphismDomination` gives a third extension \(W\to I\) with
maps to the two chosen extensions covering the identity on \(I\) and
the given \(i\), respectively. Apply `viaCocenter_natural` to those
maps and compose with `adjoint_zExtension` on both sides. Surjectivity
of \(W\to I\) on Hasse kernels gives the required cancellation. For
a torus target the projection from its extension was already adjoint
to the fixed torus pairing, so the descent recovers that pairing.

The same surjectivities give uniqueness. Adjointness for a cocenter
quotient determines the source pairing from the target pairing.
Adjointness for a \(z\)-extension determines the target pairing from
the source pairing. Thus any natural extension of the torus family
coincides with this one. `reductive_cocenter` and `reductive_zExtension`
give the corresponding computation rules for arbitrary choices of the
two projections.
