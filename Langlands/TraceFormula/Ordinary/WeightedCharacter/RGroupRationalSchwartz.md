# Central Schwartz estimates for normalized standard induction

`RGroup.RationalSchwartzStatement` uses a connected reductive group $G$ over a
nonarchimedean local field $F$, a maximal split torus and a generic cocharacter.
One compact open $K$ with $G(F)=P_0(F)K$ works for all standard parabolics
$P_I$ and all irreducible admissible smooth complex representations $\pi$ of
$M_I(F)$ square-integrable modulo a central subgroup $C$ for a specified
quotient Haar measure. The normalized induction $A$ is nonzero, admissible
and unitarizable.

Let $Z$ be any closed central subgroup of $G(F)$. It lies in $M_I(F)$. Suppose
$\pi$ acts on $Z$ by a given circle-valued character $\zeta$. For any invariant
positive definite form on $A$, its Hilbert completion satisfies `SchwartzData`
for $Z,\zeta$, any compatible group, subgroup and quotient measures of the
stated types, the spherical function $\Xi_K$, and the height

$$\tau(g)=\inf_{z\in Z}\operatorname{rationalHeight}(\rho_{\rm mat},zg)$$

of any closed matrix realization of positive degree. In particular the central
character persists, each compact open fixed space is finite dimensional, its
matrix coefficients are bounded by multiples of $\Xi_K$, and a polynomially
damped square of $\Xi_K$ is integrable on $Z\backslash G(F)$.

This is an internal specialization of the normalized induction estimates,
central quotient height descent and fixed-space comparison under completion.
The two central subgroups $C$ and $Z$ have different roles and need no inclusion
between them. The scalar action follows from parabolic covariance and triviality
of the half modulus on the center. The ambient weight estimate uses
`rationalXiSquareIntegrable_of_upperBound` and `rationalXiUpperBound`. The result
supplies the analytic hypotheses for `RGroup.SchwartzCharactersStatement`.
It makes no assertion about the intertwining basis.
