# The coroot coordinate of a standard block

Use the source $X=Q$ and target $Y=P$ of the global standard operator
$M_{P|Q}$. In Finis, Lapid and Müller, §§2.2–2.3, pp. 177 and 179, the root
in $P|_\alpha Q$ is positive for $P$. The coordinate is evaluation on
$v=\alpha^\vee$, and a direction of differentiation must pair to one
with $v$. Proposition 1 (3.1), p. 183, takes the norm on the source block.
The following is an internal sufficient criterion for the single-variable
assertion used there and in Müller and Wakatsuki, Theorem 11.1,
pp. 15–16 after (11.2).

## Input in the induced model

Fix two `ProperLevi.InducingParabolic` presentations over a number field,
with one induction datum and Levi. Use a finite real basis $d$ of $H$, and
write $z$ for a real-linear map from $H$ to $\mathbb C$. Imaginary means
that every value has real part zero. A complex-linear map $C$ sends these
parameters to complex character parameters of $X$.

`X.WallChart Y C v` requires compatibility of the embedded Levi and measures,
a rational target Levi, the identity Weyl conjugation and unipotence of the
target radical. Imaginary parameters map to imaginary parameters. There is
a common affine closed overgroup $R$ inside $G$ for which the fixed compact
is Iwasawa. Both embeddings into $G$ factor through $R$, and $C$ takes the
kernel of evaluation at $v$ into the image of restriction from $R$ to $X$.
This last requirement concerns only linear maps on parameters. In the wall
application $H$ is the real character dual of the Levi. Identifying the
coroot and proving the lift for an adjacent pair are geometric inputs.

`X.StandardBlock Y C d iU iV T` uses linear isometric embeddings of normed
complex spaces into the respective completed discrete induced spaces. Each
source vector has a square-integrable inducing form representing it and one
`X.Expansion Y` for that form which represents the image under $T(z)$ at
**all** imaginary $z$, using the coefficients at $Cz$. Thus the expansion
agrees with the standard intertwining integral in the regular region and
continues it meromorphically with regular values on the imaginary axis.
The predicate also requires analyticity of the block in the complex basis
coordinates near every imaginary point. It does not construct the block or
establish preservation of a level or type.

## Conclusion and origin

`AdjacentRestrictionStatement` takes finite-dimensional blocks as above and
a real-valued $\omega$ with $\omega(v)=1$. Put $\Phi(s)=T(s\omega)$. At
each imaginary $z$, the statement asserts analyticity of $\Phi$ at $z(v)$
and, for all sufficiently small complex coordinate changes $x$,
$$
T(z+d.\mathrm{constr}(x))=\Phi((z+d.\mathrm{constr}(x))(v)).
$$
For any complex-valued direction $\xi$ with $\xi(v)=1$ the map
$u\mapsto T(z+u\xi)$ has complex derivative $\Phi'(z(v))$ at zero.
The function $t\mapsto\|\Phi'(it)\|$ is continuous and Borel measurable.
In particular, when $z(h)=i\ell(qh)$ for a real linear projection $q$
and real functional $\ell$, the norm is `adjacentNorm Φ` at $\ell(qv)$.
No integration estimate is asserted here.

The criterion comes from
`IsIwasawaCompact.intertwiningOperator_add_parameterRestrict` in
`Langlands.Global.AdelicIntertwiningParameterShift`. For imaginary points
with the same coordinate the shift lifts, and the regular integral is
unchanged. Its scalar expansions can be compared by meromorphic uniqueness,
since imaginary translation preserves the regular region. Equality on the
imaginary slice determines the analytic germs by uniqueness on a totally real
slice. Restricting a germ to a line then explains the derivative and the
continuity claim.

Sources are `finis-lapid-muller-2011-spectral-absolute`, PDF SHA-256
`86271ace3fa54466817c3e6cc993a5a0b0dc8f287de5b69bda5832c9cb613746`, and
`muller-wakatsuki-2607-18870-v3`, PDF SHA-256
`4394d09801144080ef2b3fd373731d6f7728082672b7713cbd7a8b56ed317f6a`.
