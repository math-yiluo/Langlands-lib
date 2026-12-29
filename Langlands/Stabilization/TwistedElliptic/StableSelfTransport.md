# A comparison with the identity transport for stable conjugation

`SpecialIndexProof.transports_of_mem` handles the class group part of the
[special index reduction](SpecialIndexReduction.md). Let $X$ be a special
datum at $q$ and let $t\in I_q$ identify $q$ with itself. The assertion
is that the identity topological automorphism of `X.R.ClassH0` realizes
the transport by $t$. It uses the three hypotheses of the reduction.

## A distinguished transport

By `StableModel.range_onPoints`, $t$ is the image of a geometric point $v$
of the stable model under its inclusion $i$. The geometric map for the
comparison is $e(g)=t^{-1}gt$. Choose $v$ for the adjustment in
[`TorusResolution.Alignment`](RationalTransport.md). The ambient equation
then reads

$$i(v)e(g)i(v)^{-1}=t(t^{-1}gt)t^{-1}=g$$

on the image of the torus. In `selfAlignment` all four maps on tori are
identity isomorphisms, so the cover, stable and quotient squares commute.
The discrepancy of the identity is trivial. In `selfCorrection` all three
families of morphisms $Z,V,W$ are constant with value the zero morphism,
which takes every geometric point to the group unit. This gives local
constancy, the required central condition, and both discrepancy equations.

The three torus maps acting on coefficients also act as identities on
geometric adelic points, by `TorusResolution.atWide_id`. The three
correction terms give units there by `atWide_zero`. Thus all six equations
of `Alignment.Induces` hold for `CoeffComplex.Transport.refl`
(`selfInduces`).

## Comparison with an arbitrary transport

The identification by $t$ gives an [inner comparison](InnerComparison.md)
by `TwistedInnerForm.Identifies.innerComparison`. Its scheme isomorphism
acts on geometric points by $e$, by `InnerFormTransport.geomIso_innerIso`.
The quasi-split group is connected reductive. `InnerCorrectionStatement`
therefore supplies a correction for each alignment, and
`TorusResolution.InducedTransportStatement` supplies an induced transport
for each choice of correction.

For every such transport, `InnerHomotopyStatement` gives a homotopy to
the distinguished transport above. `Homotopy.onH0_eq` and
`CoeffComplex.Transport.onH0_refl` identify its map on degree-zero
classes with the identity. This proves all clauses of `Canonical` for
the identity continuous multiplicative equivalence.
