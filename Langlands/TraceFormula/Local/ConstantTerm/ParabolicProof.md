# Agreement of the normalized constant terms

`constantTermParabolic` proves [ConstantTermParabolicStatement](Parabolic.md).
Let `P` be a twisted Levi chart with locally constant modulus. Suppose the Haar
measures `du` and `dk` on its factors satisfy the Iwasawa formula for `dg` and
`dm`. Then `P.parabolicChart h du dk` satisfies `ParabolicChart.Iwasawa dg dm`,
and its `constant` agrees pointwise with `P.constantTerm dg dm` on every
Schwartz–Bruhat function for every character `ω`.

## Proof

The two Iwasawa maps send $(m,(u,k))$ to $(i(m)u)k$ and $i(m)(uk)$.
Associativity identifies the maps, so the given pushforward equality proves
the measure convention for the induced chart.

The given Haar measures witness `P.IsProductHaar (du.prod dk)`. The
uniqueness clause of [`iwasawaMeasure`](IwasawaProof.md), applied to this
product and the given Iwasawa equality, identifies $du\times dk$ with
`P.radicalMeasure dg dm`. This uses uniqueness of the product as a measure
on $U\times K$, without requiring separate normalizations of the factors.

After substituting $du\times dk$ for `P.radicalMeasure dg dm`, both
expressions reduce by definition to

$$
\sqrt{\delta_P(y)}\int_{U\times K} \omega(k)\,f(k^{-1}j(y)uk)\,d(du\times dk)(u,k).
$$

The induced chart takes `NNReal.sqrt (P.modulus y)` as its positive root.
The equality compares identical Bochner integrals and needs no continuity
assumption on the character. It makes no assertion of absolute convergence.

## Normalization

The measure convention comes from Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, §I.3.1, pp. 56–57
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
For the test integral both [the Levi chart](Basic.md) and [the parabolic
chart](../../../Endoscopy/SimultaneousTransfer/ParabolicIntegral.md) follow
Waldspurger, *La formule des traces locale tordue*, §5.4, p. 125
(`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
This choice matters because the test formula printed on p. 56 of the book
conjugates by $uk$, weights by $\omega(k)^{-1}$ and omits the square root.
