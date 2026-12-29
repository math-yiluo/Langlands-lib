# Pointwise independence of the normalized constant term

`constantTermIndependence` proves `ConstantTermIndependenceStatement` in
[`Basic`](Basic.md). At a point \(p\) with the stated Jacobian and measure
data, the two normalized constant terms have equal Levi orbital integrals.
Their radicals and compact subgroups may differ.

## Proof

The equality \(i_P=i_Q\) identifies the restrictions of the character and
shows that the same measure-preserving isomorphism \(e:A\simeq H\) restricts
the group inclusion for both charts. The equality \(j_P=j_Q\) transports
\(H\leq Z_G(j_P(p))\) to \(H\leq Z_G(j_Q(p))\). The proof then identifies
the two ambient `weightedOrbit` functions on \(H\backslash G\). After
rewriting the twisted inclusion, the centralizer proofs agree by proof
irrelevance. This equality of functions both transports integrability to the
second chart and identifies the integrals against the common measure `r.ν`.

Apply [`constantTermOrbital`](OrbitalProof.md) to each chart with the given
continuous compactly supported test and the continuous character, using
triviality on the respective radical. Take \(d_M=1\) in both applications.
The hypothesis on the two factors, cast from nonnegative reals to complex
numbers, permits the same choice
\[
 d_G=\sqrt{\delta_P(p)}\,a=\sqrt{\delta_Q(p)}\,b.
\]
Thus each Levi integral equals \(d_G\) times the same ambient orbital
integral. The argument also covers a character nontrivial on \(H\), when
both sides vanish by the orbital identity.

## Scope and sources

This is the pointwise step in the independence of the induced map on
invariant quotients in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, §I.3.1, pp. 56–57
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
It requires the comparison data at the specified point and makes no
assertion about separation of invariant classes. As explained in `Basic`,
`LeviChart.constantTerm` uses the factor \(\sqrt{\delta_P(y)}\) and
integrand \(\omega(k)f(k^{-1}j_P(y)uk)\) of Waldspurger, *La formule des
traces locale tordue*, §5.4, p. 125
(`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
