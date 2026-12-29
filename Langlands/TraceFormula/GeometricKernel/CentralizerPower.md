# Powers of regular centralizer points

Let \(s\) be strongly regular and let \(Z\) represent its twisted centralizer.
Write \(T=Z^\circ\), \(j:T\to G\), \(C=Z(\mathbb A)\cap G(\mathbb A)^1\),
and \(\Delta=Z(F)\). We use the subgroup model of \(C\) in the ambient
norm-one group. Given `IdentityComponent.PowerLift` for \(Z\) of exponent
\(e>0\), `centralizerPower` is the continuous homomorphism
\[
 p:C\longrightarrow T(\mathbb A),\qquad j(p(a))=a^e.
\]
Its values are taken in the **full** adelic torus. The torus characters may
detect directions invisible to the ambient characters.

The representation of the fixed subgroup identifies the twisted centralizer
condition on an adelic point with membership in the image of \(Z\).
Applying `PowerLift.lift_point` to this preimage gives existence. The
inclusion of the smooth connected affine torus is monic, hence a closed
subgroup by `HomImage.isClosedSubgroup_of_mono`. The induced adelic map is
a closed embedding. This proves uniqueness and continuity, and reduces
multiplicativity to commutativity in the regular centralizer.

`centralizerPower_rational` shows \(p(\Delta)\subseteq T(F)\).
For \(a\in\Delta\), \(a^e\) is rational in \(G\). Membership in the image of
the closed subgroup can be tested on its adelic image by
`rational_mem_adelicPoints_range_iff`. Injectivity identifies the resulting
rational lift with \(p(a)\).
