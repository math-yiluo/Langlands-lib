# Continuity and openness of the induced comparison

`innerContinuity` proves `InnerContinuityStatement`. Once an alignment
and correction inducing the given transport are fixed, the argument
uses only these data and the torus resolutions. In particular the
geometric isomorphism \(c\) of the last tori need not be defined over
the ground field.

Write \(T,U\) for the two last tori. Apply `Adelic.exists_norm_level`
to \(c\) and the correction morphisms \(V,W\). This gives a finite
Galois extension \(L/F\) splitting both tori, an isomorphism
\(d:T_L\simeq U_L\) recovering \(c\), and a uniform restriction
property for the correction morphisms.

On the adelic points of \(\operatorname{Res}_{L/F}T_L\) use the two
maps `Adelic.normFamily` associated to the identity and to \(d\).
They are continuous and open by `Adelic.normFamily_continuous_open`,
and they send the identity to the identity.

Choose a section \(s\) of restriction from \(\Gamma_F\) to
\(\operatorname{Gal}(L/F)\). An adelic point of the restriction
corresponds to a point over \(L\otimes_F\mathbb A_F\). Denote its
extension to \(\bar F\otimes_F\mathbb A_F\) by \(z\). The two norm
values extend to
\[
  \prod_k s(k)z,\qquad \prod_k s(k)c(z).
\]
Indeed `extend_normFamily` applies the point formulas for the Weil
restriction map and the Galois norm. Extending the tensor norm gives
the product of the conjugates. Scalar extension intertwines each
conjugate with the action of its chosen lift. For the second product
the point comparison over \(L\) identifies the extended image under
\(d\) with `atWide c.hom` applied to \(z\).

For any \(\sigma\in\Gamma_F\), left multiplication by \(\sigma|_L\)
permutes the indices. The elements \(\sigma s(k)\) and
\(s((\sigma|_L)k)\) restrict equally to \(L\), so they act identically
on \(z\) and give equal values of \(V\) and of \(W(\rho,-)\) for every
\(\rho\). This verifies `Correction.NormPair`. The criterion
`Induces.continuous_open_of_normPair` now gives continuity and
openness on degree-zero adelic classes.
