# A regular class on the norm-one quotient

Let $H=G(\mathbb A)^1$, let $d$ be the adelic image of a rational regular
point and let $C$ be its twisted centralizer in $H$. Write $C_F$ for the
rational subgroup of this centralizer. Fix compatible orbital measures
$M$. The function `normOneWeight` integrates the flag sum of
`RegularFlagOrbital` with trivial character,
$$
 W_p(x)=\int_{C_F\backslash C} w_p(d,cx)\,dc.
$$
The definition allows the endomorphism used in the quotient to be
specified explicitly. The results below take it to be the restriction
of the given twist to $H$. The integral agrees with
`centralizerFlagWeight` for the trivial character. Its description by
`heightWeight` makes it independent of the representative of $Cx$.

For a continuous character $\omega$ trivial on rational points,
`flagOrbitalFunction_factor` identifies the descended integrand with
$W_p(x)\phi_f(Cx)$. Here $\phi_f$ is `ellipticOrbitalFunction`, defined
for all these classes. It is zero when $\omega$ is nontrivial on $C$,
and otherwise equals $\omega(x)\bar f(x^{-1}d\theta(x))$, with $\bar f$
the positive-centre average. This follows by applying the character
identity for the height weight on a representative. This factorization
works in arbitrary rank.

## One orbit of simple roots

Let $a$ be the corresponding orbit weight and $c$ the regular slope.
The displacement formula of `RankOneSlope` gives the pointwise identity
$$
 W_{p+u}\phi_f-W_p\phi_f=c\,a(u)\phi_f.
$$
Take an adelic test and assume also that $\omega$ is trivial on the
canonical positive centre. Choose a step $u$ so that $p+u$ and $p+2u$
lie in the range of the deep truncation formula. The integrand at $p$
is twice the first integrand minus the second, hence absolutely
integrable. Integrating this relation gives the two-sample continuation
of the polynomial of degree at most one. Thus `integrated_regularNormOne`
identifies the geometric integral at every $p$ with the weighted orbital
integral. No assumption on the action on the split centre is needed.

For an elliptic class the unweighted integrability theorem already
applies. Otherwise $c>0$, so taking a difference with $a(u)=1$ proves
integrability of $\phi_f$. The same difference gives
`regularLinearTerm_normOne`, the identity of the linear coefficient
with $c\int_{C\backslash H}\phi_f$. These deductions use the norm-one
quotient throughout.
