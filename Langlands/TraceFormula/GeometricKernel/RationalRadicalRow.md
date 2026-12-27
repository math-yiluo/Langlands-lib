# The rational radical row of the twisted diagonal

Fix a standard twisted parabolic with radical $N$ and a rational Levi
element $m$. Suppress the principal embedding into the adelic group.
`rationalRadicalRow` is the following sum at the chosen representative
$x$ of $[x]\in N(F)\backslash N(\mathbb A_F)$.

$$\sum_{n\in N(F)} f(x^{-1}nm\theta(x))$$

If the rational radical centralizer of the quasi-semisimple part $s$ of
$m$ is trivial, `conjugationRow_mk` identifies this sum for **every**
representative with the periodized conjugation row. Under the same
hypothesis, `integral_rationalRadicalRow` assumes only integrability of
$u\mapsto f(um)$ on the adelic radical. It proves absolute convergence
for every representative of almost every coset, integrability of the row,
and equality of its average with $\int_{N(\mathbb A_F)} f(um)\,du$.
The quotient has mass one and the radical lattice has covolume one.

The reindexing uses two bijections. `latticeEquiv` identifies rational
radical points with the lattice by the principal map. The other bijection
sends $y$ to $y^{-1}m\theta(y)m^{-1}$. Its surjectivity follows from
`RadicalDefect`. For injectivity, equality of two values gives equality
of the corresponding twisted conjugates of $s$ by uniqueness of the
quasi-semisimple part. The two conjugators therefore differ by a member
of the trivial radical centralizer. The sum and its absolute convergence
now transport along both bijections, and `RadicalPeriodization` gives
the integral.

`radicalCentralizer_eq_bot` shows that a `RegularModel` for $s$ suffices.
For a rational radical centralizer element $y$, both $ym$ and $m$ have
quasi-semisimple part $s$ by `isSemisimplePart_mul_iff`. The theorem
`eq_of_regular_semisimplePart` forces each to equal $s$, so $y=1$.
