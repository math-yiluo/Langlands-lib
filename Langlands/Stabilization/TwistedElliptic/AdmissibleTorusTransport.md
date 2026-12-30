# Transporting a preserved torus to an admissible torus

`AdmissibleTorusTransportStatement` assumes `FixedWeylStatement` in the
same universe. Let \(q\) be a semi-special point in a quasi-split chart
over a number field. Suppose that the geometric points \(A\) of the torus
in a Borel pair preserved by \(q\theta\) are Galois invariant. No descent
condition is imposed on the Borel subgroup.

There are an endoscopic torus \(Y\) and a geometric point \(d\) of the
ambient group such that, writing \(B\) for `Y.incl.range`,

* \(d^{-1}q\theta(d)\) belongs to \(B\),
* \(d^{-1}\sigma(d)\) belongs to \(B\) for every Galois element, and
* \(dBd^{-1}=A\).

In particular, since \(B\) is abelian, the conjugation \(B\to A\)
commutes with Galois action. This statement concerns only geometric
points and does not assert the innerness needed for a special pair.

This is an internal step toward the elliptic representative assertion of
`EndoscopicPairStatement`. Use a model for the torus of the preserved
pinning as reference, compare the two pairs by `PreservedPairTransportStatement`,
and apply `FixedWeylCorrectionStatement`. The corrected reference torus
descends by the criterion of `MarkedIndex.descends`.
