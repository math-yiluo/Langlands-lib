# Comparing the images of ambient abelianizations

`rationalAmbientCompatibility` proves the ambient identity of
[`RationalAmbientCompatibilityStatement`](RationalTransportSteps.md)
in Labesse IV.2.1. It uses the right translation argument of
[`rationalAmbientReduction`](RationalAmbientReductionProof.md), with the
translation formula supplied directly by
[`Enlargement.classOf_translate`](SpecialBracketReductionProof.md).

Choose an enlargement and use the special space correspondence to obtain a
coset $c$. Given an adelic group element $g$, choose its translate $c'$
of $c$ and an abelianization $y$ of $c$. If $z$ is an ambient
abelianization of $g$, equivariance gives the abelianization of $c'$ by
multiplying $y$ by the image of $z$. On the transporter side
`Corresponds.rightTranslate` identifies the corresponding right translate.
The formula for its class multiplies the original class by the image of
the inner abelianization $z'$ of $g$.

Apply the [coset class comparison](RationalClassCompatibility.md) at
$c'$ and $c$. The two product formulas share the factor corresponding to
$c$. Cancelling it gives the comparison of the images of $z$ and $z'$.
