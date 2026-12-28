# Transporting the split component by an inner comparison

Let \(e:I_{\bar F}\simeq J_{\bar F}\) be an isomorphism of group schemes
over the algebraic closure of a number field. Suppose that for every
\(\sigma\in\mathrm{Gal}(\bar F/F)\) there is a \(c\in J(\bar F)\) such that
\[
 e(\sigma x)=c\,\sigma(e(x))\,c^{-1}
\]
for all geometric points \(x\). This is the discrepancy condition on the
stable subgroups in `InnerComparison.subgroupIso`. We prove the following
consequences for use in comparing ellipticity.

* If \(J\) is affine, `InnerComparison.centralSplitTorus` transports a
  central split torus \(a:A\to I\) to a central split torus \(b:A\to J\)
  with \(b_{\bar F}=e\circ a_{\bar F}\).
* If both groups are affine, `InnerComparison.splitComponent` proves
  that \(b\) is a split component whenever \(a\) is.

The descent argument in `descends_of_geom_equivariant` adapts the
comparison on sections in `RealCompactFormDescent`. For a smooth affine
source and affine target, equivariance on geometric points gives a
commutative square on sections after scalar extension. Here
`IntegralModel.galoisDescentIso_baseChangeBasePoint` identifies the
action of the descent isomorphism on extended sections with rational
conjugation. This conjugation is bijective, so cancelling the source
descent isomorphism lets us test the square on all rational points over
\(\bar F\). The base changed source is reduced and locally of finite
type, and the target is separated. Thus agreement on those points
implies equality of morphisms. `Descent.GaloisHom.exists_hom` then gives
the homomorphism over \(F\).

Apply this argument to \(e\circ a_{\bar F}\). Its value on \(\sigma x\)
is central, so the inner automorphism in the discrepancy equation acts
trivially. This proves the required equivariance. Faithfully flat
descent reflects both centrality and the closed immersion property,
and the source is the original split torus.

For maximality, take a factorization of \(b\) through any central split
torus of \(J\). Transport the latter back along \(e^{-1}\), using
`InnerComparison.reverse_discrepancy`. The same map on the source
tori now gives a factorization of \(a\), since the equality can be
checked after faithfully flat pullback. Maximality of \(a\) says that
this map is an isomorphism, as required.
