# A uniform bound for the modified geometric diagonal

`Adelic.BoundednessStatement` gives a sufficient estimate for the
integrability step in `Adelic.AbsoluteConvergenceStatement`. Its inputs
are the statements on cutoff bounds, relative expansion, orbit pairing,
Siegel support, derivative growth, radical decay and relative decay. It
uses a connected reductive group over a number field, a maximal split
torus with a generic cocharacter, the relative reflection data, a
pair-preserving automorphism with based action transporting the standard
subgroups, and compact factors for the given Iwasawa subgroup with
Siegel covering and relative partition.

There is to be a single $c$ such that, whenever all simple root values
of $p$ are at least $c$,

$$
\sup_{x\in G(\mathbb A)} |k_s^p(x)| < \infty.
$$

Here $f$ is an adelic test and $\omega$ takes values in the circle.
The statement assumes invariance of the diagonal by the positive split
centre. For each twisted standard parabolic with underlying group $P$
and radical $N$, the parabolic diagonal must be invariant by $P(F)$
and membership of $d\in P(F)$ in $s$ unchanged under $d\mapsto d\theta(u)$
for $u\in N(F)$. These are the invariances needed from the character,
central average and restriction to rational classes. Only the threshold
is uniform in $p,\omega,f,s$.

The purpose of the estimate is to pass from rapid decay on each
truncated Siegel set to a uniform bound on the sum over rational
cosets. For a finite family of representatives $y=\gamma x$ of
nonzero terms, choose $y_0=\gamma_0 x$ minimizing matrix height. Then
$yy_0^{-1}=\gamma\gamma_0^{-1}$ is rational and its height is bounded
by a constant times the square of the height of $y$. This motivates
using twice the rational summability exponent in the relative decay
bound. The norm is taken after the signed parabolic sum within each
relative kernel.

## Origin

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 9864–9921. The pointwise bound is an auxiliary sufficient
condition for the integral over the finite-volume automorphic quotient
in Theorem 9.1.2. It is formulated before the finite sum over classes.
