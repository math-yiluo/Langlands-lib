# From a fixed parabolic to opposite half shifts

In Arthur, *A stable trace formula I*, §3, p. 48, the scalar in the
operator product is $r_Q(\Lambda;c_\lambda;P)\mu_Q(\Lambda;c_\lambda;P)$.
The coefficient $r_M^L$ uses instead the opposite-parabolic shifts of
(3.7) on p. 42. The following correction relates these products. Its
form follows from Arthur, *Canonical normalization of weighted characters
and a transfer conjecture*, §2, pp. 4–7, especially the definition of
$\mu$ and the proof of Lemma 2.1.

Fix a reference chamber $P$. For each root in $P$, write $p,n$ for the
two directional **relative** ratios at a regular point, expressed in the
same signed real coordinate. Both are real analytic near zero with value
one there. The negative direction is the one used when the chamber $Q$
reverses the sign of this root. Root scaling and the imaginary unit are
included in the functions. Write $p_h=p(v/2)$ and $n_h=n(v/2)$ for the
half shifts at increment $v$. The relative Plancherel shift is
$(p_h n_h)^{-1}$. The factors per root are

| Family | Root in $Q$ | Root outside $Q$ |
| --- | --- | --- |
| `fixed` | $1$ | $n(v)/(p_h n_h)$ |
| `opposite` | $p_h$ | $n_h$ |
| `adjust` | $p_h$ | $p_h n_h^2/n(v)$ |

The last row is valid near zero. There the denominators are nonzero
simultaneously for all roots, and `adjust_mul_fixed` gives the second
row as the product of the first and third.

The definition of `adjust` factors out $\prod p_h n_h$. This common
factor tends to one. What remains is `OutsideSplitting.correction` for
the inverse negative ratios. By `correction_limits` the face limits are
one at the inducing Levi and zero at all other Levis. Multiplication by
the common factor preserves these limits. The correction agrees across
walls because a root changing sign has zero increment on the wall.
Analyticity near the origin and a common smooth cutoff now give
`ShiftRatios.representative`. The realization of the signed ratios by
particular intertwining operators remains a separate hypothesis.
