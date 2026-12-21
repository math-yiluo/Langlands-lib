# Pullback of square-integrable inducing forms

`Langlands.TraceFormula.TwistedDiscrete.inducingFormPullback` proves
`InducingFormPullbackStatement`. This is the comparison at zero spectral
shift for the inducing functions themselves. Write $P=MU$ and $Q=NV$ for
the two presentations, $f=\tau^{-1}$ for the map on adelic points, and
$b\colon N(\mathbb A)\to M(\mathbb A)$ for the given Levi isomorphism on
points. Let $K'=f^{-1}(K)$. The function to transport is
\[
 w(g)=\chi(f(g))v(f(g)).
\]
The proof treats the three conditions of `IsSquareIntegrableInducedForm`
separately.

## Automorphy

First multiply by $\chi$ on the source. Since $\chi$ kills $G(F)$,
`adelicRadicalCharacter` puts the join of the images of $U(\mathbb A)$ and
$M(F)$ in its kernel. This preserves the required left invariance.
Continuity and the growth estimate follow from continuity of $\chi$ and
$|\chi|=1$.

On the infinite points the character, viewed as a homomorphism to
$\mathbb C^\times$, is smooth by `finiteDimensionalUnitHomSmooth`. At the
finite places take a compact open subgroup mapped into the ball of radius
$1/2$ about $1$. All positive powers of each character value remain in that
ball, forcing the value to be $1$. Intersect this subgroup with the level
of $v$.

Writing $T$ for multiplication by the infinite character, the infinite slice
at the finite point $d$ becomes $\chi_f(d)T(v_d)$. The right compact
translates of $\chi v$ lie in the image under multiplication by $\chi$ of
the finite-dimensional span of the translates of $v$, since each translation
introduces only a scalar character value. For the enveloping centre,
`exists_centerShift_plotSmoothMultiplication` gives a single algebra map
$\theta$ with $zT=T\theta(z)$ on smooth functions. If the finite-codimensional
ideal $J$ annihilates all slices of $v$, its inverse image under $\theta$
annihilates all the twisted slices. `quotientFinite_comap` gives the required
finite dimension of the quotient.

Next `quotient_map` uses the commuting diagrams on the two embeddings
and naturality of rational points to send the target left subgroup into
the source left subgroup. On infinite points the compact condition follows
by naturality of the infinite inclusion. Apply `automorphicLeviPullback` to
the identity parabolic of $G$ with trivial radical, Levi embedding
$\tau^{-1}$ and translating point $1$. This transfers automorphy between the
two choices of differential data, giving growth for the restriction of the
source matrix representation along $\tau^{-1}$.

To change to the target representation, `change_matrix` first uses equivalent
positive-size embeddings for both closed embeddings. This also handles
size zero. `closedImmersionAdelicHeightDomination` bounds the first height
by $B$ times a power of the second. Substitution in the height growth bound
and conversion back to matrix growth finish the transfer.

## Split equivariance

The map $b$ sends the canonical split component of $N$ into that of $M$.
Compare the ambient character with the trivial character by
`leviSplitCharacter`. Their equality on $A_G$ implies equality on the
embedded $A_M$. Hence the character contributes no factor when translating
by an element of $A_N$. The embedding diagrams and
`modulusParameterIsomorphism` identify the pullback of the half-modulus
parameter of $P$ with that of $Q$, giving the required transformation law.

## The quotient integral

The restriction $t\colon K'\to K$ of $f$ is a topological group
isomorphism. It preserves Haar probability by uniqueness. On the canonical
quotients $[N]\to[M]$ the induced map $\bar b$ sends the canonical measure
to a finite positive multiple of the source presentation's measure by
`map_canonicalMeasure`. Thus the same scalar relates the product measures
under $t\times\bar b$.

Write $V_P(v;m,k)$ for `normalizedLeviValue`, the value of $v$ at the
embedded $m$ times $k$, multiplied by the inverse half-modulus factor.
Its squared norm gives the integrand by `sq_norm_normalizedLeviValue`.
For a representative $n$ of a class in $[N]$, invariance of $V_P$ under
$A_M M(F)$ allows the chosen representative of $\bar b([n])$ to be replaced
by $b(n)$. The diagrams, half-modulus comparison and $|\chi|=1$ give
\[
 |V_P(v;b(n),t(k'))|^2=|V_Q(w;n,k')|^2.
\]
Integrability therefore follows by scaling the original measure and composing
with the measure-preserving product map into that scaled measure.

## Inverse

Reverse the four isomorphisms and take $\psi=(\chi\circ f)^{-1}$, with
pointwise inversion. This continuous character kills the canonical rational
subgroup by `map_mem_canonicalRationalSubgroup`. Applying the forward result
to $w$ with $\psi$ recovers $v$ pointwise by cancellation. This proves the
reverse implication with the same hypotheses.
