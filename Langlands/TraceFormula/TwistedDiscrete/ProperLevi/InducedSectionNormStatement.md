# Continuous inducing sections in the weighted Iwasawa norm

`InducedSectionNormStatement` concerns a rational parabolic $P=MU$ of a
connected reductive group over a number field, an Iwasawa compact $K$
and a Levi Haar measure compatible with the ambient Haar measure. It uses
$\operatorname{vol}(K)=\operatorname{vol}(U(F)\backslash U(\mathbb A))=1$.
Take coordinates $y$ on the height space dual to the given parameter basis
and a nonnegative continuous compactly supported $\beta$ of integral one.
The norm is the `inducedL2Measure` norm of `inducedRestriction`, with square
$$\int_K\int_{M(F)\backslash M(\mathbb A)}
 \beta(y(H_M(m)))\delta_P(m)^{-1}|\varphi(mk)|^2\,dm\,dk.$$
Here $H_M$ is read on $P$ via the Levi inclusion. A continuous function
$\varphi$ is left invariant by $U(\mathbb A)M(F)$ and satisfies
$\varphi(bg)=\delta_P(b)^{1/2}\varphi(g)$ on $A_M$. Assume its restriction
belongs to this weighted $L^2$ space. The statement requires that vanishing
almost everywhere there implies pointwise vanishing, and that every right
translate belongs to the same ambient $L^2$ with the same norm and varies
continuously in it. Membership in the closed discrete induced subspace is a
further question. Neither compact finiteness nor cuspidality is imposed.

This is a consequence of the Iwasawa integration and normalized induced
action in J. Arthur, *An introduction to the trace formula*, §7, printed
pp. 32–33 (PDF pp. 44–45, `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`,
SHA-256 `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`).
Arthur works over $\mathbb Q$ and puts the half modulus in the action.
Absorbing it into the function makes the action ordinary positive right
translation at parameter zero. The two copies of the half modulus in the
square cancel the inverse modulus along $A_M$, leaving the mass of $\beta$.
The statement uses the corresponding number field construction of
`AdelicSpectralTransformSpaces`.

The erratum for p. 93 in Labesse and Waldspurger, *La formule des traces
tordue d'après le Friday Morning Seminar* (`labesse-waldspurger-2012-friday-morning-seminar`,
`1204.2888.tex`, chapter `Erratum`, correction beginning with the inner
product, file SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
folder SHA-256 `5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`)
explains the need for compact and Levi integration. For a proper parabolic,
$A_M M(F)U(\mathbb A)$ is nonunimodular. The right-invariant measure on
$P(F)\backslash G(\mathbb A)$ can instead be applied to a height-weighted
square. Right translation shifts that height by a quantity depending on
$k$ alone in the Iwasawa coordinates. At each $k$, a central Levi translation
absorbs the shift. This explains the norm identity formulated here. This
module states the result without proving it.
