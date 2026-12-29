# Real coordinates on centralizer height classes

Let \(s\) be a strongly regular twisted element over a number field.
Write \(Z\) for its centralizer, \(j:T=Z^\circ\to G\) for the inclusion,
\(C=Z(\mathbb A)\cap G(\mathbb A)^1\), and \(N\) for the common kernel
of the flag heights for the given truncation data and based action.
`centralizerChart` gives a homeomorphism
\[
 N\backslash C \longrightarrow V
   = \ker(\mathfrak a_T\longrightarrow\mathfrak a_G),
 \qquad [a]\longmapsto \ell(a)
\]
using the relative logarithm of `CentralizerLog`.

For any torus \(U\), `torusSection_exists` proves finite dimensionality
of \(\mathfrak a_U\) and constructs a `TorusSection U`. The latter records
a continuous multiplicative lift of the additive real character dual,
right inverse to the logarithm and with image a positive split component.
The proof chooses a split component, uses injectivity and finite index of
character restriction to identify the real dual with the split torus
dual, and applies the positive torus `logSection`. Split coordinates give
finite dimensionality, which passes to \(V\).

`TorusSection.relativePoint` restricts a lift along a subspace mapping
to zero in the ambient character dual. Naturality of the logarithm puts
its image in the ambient norm-one subgroup. In the centralizer case
the represented fixed subgroup equation gives the additional twisted
centralizer condition. Thus `centralizerSection` defines a continuous map
\(\sigma:V\to C\) carrying sums to products. The normalization of \(\ell\)
on \(T(\mathbb A)\) gives \(\ell(\sigma(v))=v\).

The kernel theorem for \(\ell\) and `flagHeightKernel_eq` give
\(\ell(a)=\ell(c)\) precisely when \(ca^{-1}\in N\). Consequently the
logarithm descends continuously to the left quotient, and the continuous
map \(v\mapsto[\sigma(v)]\) inverts it in both directions.
