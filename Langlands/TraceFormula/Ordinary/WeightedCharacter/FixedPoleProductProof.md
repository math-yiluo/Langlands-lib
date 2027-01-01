# Detecting every active pole coordinate

`fixedPoleProduct` proves `FixedPoleProductStatement`. Write $f_*$  for
`rationalValuationImageMap f` and $f^*$ for restriction of characters.
For an entry $r$ write $b_r$ for the first basis vector and $a_r$ for its
specified circle value. Suppose the product is nonzero on the entire
unitary orbit of $y$.

For any nonidentity element $v$ of the ambient valuation image, evaluation
at $v$ maps the unitary character group onto the circle. Indeed, some
integer coordinate $c$ has $n=c(v)\ne 0$. Given $\exp(it)$, the homomorphism
$w\mapsto\exp(i c(w)t/n)$ is continuous on the discrete image and has
the desired value at $v$. This is `prescribe`.

Choose a point of the source group projecting to $b_r$. Functoriality of
projection identifies $(f^*x)(b_r)$ with $x(f_*b_r)$ in the descended
coordinates. If $f_*b_r\ne 1$, prescribe $a_r/y(b_r)$ there and lift the
resulting character to a unitary unramified $x$. Then the factor
$((f^*x)(b_r)y(b_r)-a_r)^{m_r}$ vanishes for $m_r\ne 0$. By induction on
the list, nonvanishing of the product implies nonvanishing of each entry,
so this contradicts the hypothesis.

Consequently every active $b_r$ maps to the identity. Every complex
unramified character evaluates to one there. A second list induction shows
that multiplication by its restriction leaves the product unchanged, since
zero multiplicities contribute one and each active coordinate is fixed.
