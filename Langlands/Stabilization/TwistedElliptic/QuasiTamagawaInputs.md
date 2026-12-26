# Inputs for the component normalization of stable centralizers

This module states two results about groups over a number field \(F\) and
an implication. The implication derives `QuasiTamagawaStatement` from
these two results, from `ConnectedTamagawaStatement` and `OrbitMeasureStatement`,
and from the reductivity of the identity component of a stable centralizer.
Throughout, \(\mathbb A_F\) is the adele ring of \(F\) and \(F_v\) the
completion at a place \(v\).

## Local component orders

Let \(H\) be a smooth affine group scheme over \(F\) with identity component
\(H^\circ\). For a field \(K\supseteq F\), `Components.Image H K` is the left
quotient of \(H(K)\) by the image of \(H^\circ(K)\), and `Components.Fixed H K`
consists of the cosets of \(H^\circ(\bar K)\) in \(H(\bar K)\) that are
fixed by \(\operatorname{Gal}(\bar K/K)\). These are the cosets of
\(D(\bar K)\) fixed by Galois, i.e. the elements of \(D(K)\), where
\(D=H/H^\circ\). At a place \(v\), `Components.localOrders H v` is the pair of
cardinalities \(a_v=\#\,H^\circ(F_v)\backslash H(F_v)\) and \(b_v=\#D(F_v)\).

`LocalComponentOrdersStatement` asserts `Components.HasLocalOrders H` for every
number field \(F\) in a fixed universe and every smooth affine \(H\) over \(F\).
That is, at every place \(0<a_v\le b_v\), and \(a_v=b_v\) outside a finite set
of places. Since `Nat.card` of an infinite type is \(0\), positivity includes
finiteness of \(a_v\) and \(b_v\).

The mathematics behind each part is as follows.

- *Finiteness.* \(H(\bar K)/H^\circ(\bar K)\) is the finite set of components
  of a group of finite type.
- *Inequality.* The map \(H^\circ(K)\backslash H(K)\to D(\bar K)\) is
  injective, because \(H^\circ\) is an open and closed subgroup scheme defined
  over \(F\), so \(H(K)\cap H^\circ(\bar K)=H^\circ(K)\). Its image consists of
  Galois-fixed cosets, because \(H^\circ\) is defined over \(F\).
- *Almost all places.* This is derived from the proof of Labesse (2001),
  §1.2, Lemma 1.1, p. 410. There, for almost every place \(v\), Lang's theorem
  gives \(H^1(\mathcal O_v,H^\circ)=1\) and \(D(\mathcal O_v)\to D(F_v)\) is
  bijective, which yields an exact sequence
  \[
    1\to H^\circ(\mathcal O_v)\to H(\mathcal O_v)\to D(F_v)\to 1 .
  \]
  So every element of \(D(F_v)\) is the component of a point of
  \(H(\mathcal O_v)\subseteq H(F_v)\), and \(a_v=b_v\).

Labesse works with quasi-connected reductive groups, but none of these
arguments uses reductivity, so the statement covers every smooth affine group
scheme.

## Covolume of the stable centralizer

`HasCovolumes I` says that every Haar measure \(m\) on \(I(\mathbb A_F)\) has a
real number \(t\) with `IsCovolume m t`. By the definition in
`Langlands.Stabilization.TwistedElliptic.ConnectedTamagawa`, this means:

- \(t>0\);
- the torsion subgroup of the rational characters \(X^*(I)_F\) is finite;
- \(X^*(I)_F\) has a basis modulo torsion;
- the rational points have a fundamental domain in \(I(\mathbb A_F)\);
- for every such basis \(\chi\) and every such fundamental domain \(s\), the
  torsion order times \(m(s\cap\mathrm{logStrip}\,\chi)\) equals \(t\).

Let \(G\) be connected reductive over \(F\), \(\theta\) an automorphism of
\(G\), and \(p\in G(F)\) with \(p\theta\) quasi-semisimple. Write \(I\) for
the stable centralizer `stable hG θ p`. `StableCovolumeStatement` asserts
`HasCovolumes I` for all such data.

This is the finite-covolume property that Labesse (2001) states for
quasi-connected groups:

- §1.1, pp. 408–409: the character group is of finite type with finite
  torsion. The logarithm of the idelic absolute value maps \(I(\mathbb A_F)\) onto
  \(\mathfrak a_I=\operatorname{Hom}(X^*(I)_F,\mathbb R)\), and
  \(I(F)\backslash I(\mathbb A_F)^1\) has finite volume.
- §1.2, p. 411: \(I(F)\) is discrete of finite covolume in
  \(I(\mathbb A_F)^1\).

Write \(n_I\) for the torsion order. Labesse (2001), pp. 410–411,
normalizes the split measure \(da_I\) on \(\mathfrak a_I\) by the form
\(\omega_{X_I}=n_I^{-1}\omega_\Lambda\). The unit box in the logarithmic
coordinates of \(\chi\) therefore has mass \(1/n_I\), including in rank
zero. The strip is the inverse image of this box. Dividing its mass in
the rational quotient by the box mass gives
\[
  \operatorname{vol}_{m/da_I}\bigl(I(F)\backslash I(\mathbb A_F)^1\bigr)
  = n_I\,m(s\cap\mathrm{logStrip}\,\chi).
\]
This volume does not depend on \(\chi\), because two bases differ by an
integral matrix of determinant \(\pm1\). Labesse (2004), §V.1, p. 523, uses
the Tamagawa number of the stable centralizer.

## The implication

`QuasiTamagawaReductionStatement` is the implication from five hypotheses to
`QuasiTamagawaStatement`:

1. `ConnectedTamagawaStatement`;
2. `OrbitMeasureStatement`;
3. for every number field \(F\) and all \(G,\theta,p\) as above with
   \(p\theta\) quasi-semisimple, the identity component of `stable hG θ p` is
   connected reductive;
4. `LocalComponentOrdersStatement`;
5. `StableCovolumeStatement`.

Hypothesis 3 is Steinberg's theorem that the centralizer of a
quasi-semisimple automorphism of a connected reductive group has reductive
identity component. Labesse (2004), §II.1, p. 483, recalls it as "the
centralizer of a quasi-semisimple element is reductive". The identity
component of the stable centralizer of \(\delta=p\theta\) is the connected
centralizer \(G_\delta\). The hypothesis is stated here only for number
fields, which is all the implication needs. It is needed to apply
`ConnectedTamagawaStatement` to the identity component.

This file states these results and does not prove them.

## References

- J.-P. Labesse, *Nombres de Tamagawa des groupes réductifs quasi-connexes*,
  Manuscripta Math. 104 (2001), 407–430; §1.1, pp. 408–409; §1.2, Lemma 1.1
  and its proof, p. 410; §1.2, pp. 410–411.
- J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst.
  Math. Jussieu 3 (2004), 473–530; §II.1, p. 483; §V.1, p. 523.
