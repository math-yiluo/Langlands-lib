# Regular classes on restricted tests in rank one

Let $H=G(\mathbb A)^1$, $d$ the image in $H$ of a rational regular
point, and $C$ its twisted centralizer in $H$. For a test $f$ in the
image of restriction to $H$, use the trivial character. The function
`normOneWeightedFunction` on the quotient has the representative formula
$$
 Cx\longmapsto W_p(x) f(x^{-1}d\theta(x)),
$$
where $W_p$ is the integral of the flag sum over the centralizer modulo
rational points in `NormOneRegular`. The representative formula follows
from `normOneWeight_mk` and descent of the twisted conjugation map.

If the permutation of simple roots has one orbit,
`restricted_regular_rankOne` proves absolute convergence on
$C\backslash H$ both with this weight and with weight one. The integral
with $W_p$ equals `restrictedFunctional` on the regular class at every
$p$. Compatible measures exist for each such class and the formula holds
for any such choice. The proof applies `integrated_regularNormOne` and
`integrable_regularNormOne` to the normalized lift of the test. Its
positive-centre average on $H$ is $f$ by `average_liftTest`.

For the identity action the orbit count equals the ordinary degree.
When this degree is one, `ordinary_regular_rankOne` evaluates `valueOn`
by the integral above at the Weyl origin with $f$ the restriction of the
input adelic test. The specialization uses `normOneTwist_refl` for the
quotient and `restrictedFunctional_identity` for the evaluation. Thus
the conjugation in this formula is $x^{-1}dx$. No ellipticity hypothesis
is used, and there is no assertion of finite centralizer covolume for
nonelliptic classes.
