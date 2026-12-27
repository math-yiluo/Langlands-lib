# Exact cancellation for the signed rational kernel

`rationalRelativeKernel` is the signed sum in `relativeKernel` with
the rational kernel in place of each radical average. For an ordinary
index $Q$ the coefficient of the rational kernel at the twisted index
$I$ is $(-1)^{e(I)}$ times `relativeCoefficient`, evaluated at $H(x)-p$.
This internal relative expression comes from applying the Siegel
partition to the full sum over rational parabolic points. Its support
can be treated for an arbitrary rational selection. The sum includes
all rational radical translates. Appendix A (x) of Labesse–Waldspurger,
arXiv:1204.2888, source `1204.2888.tex`, lines 17378–17385, replaces the
original definition of $j$ with a twisted Levi sum and integrals over
the full adelic radical centralizers. The cancellation here concerns the
periodized kernel and makes no assertion about the corrected $j$.

Fix the Siegel data, the two truncation parameters and a compact set
$\Omega$. The theorem `rationalRelativeKernel_support` gives a single
$B>0$ with the following property. If $x$ lies in the norm-one subgroup
and the truncated Siegel set of index $Q$, and the signed rational sum
is nonzero, then

$$|\alpha(H(x))|\le B\qquad\text{for every simple root }\alpha.$$

The bound is uniform in $Q$, the character, the selection and all tests
with closed support contained in $\Omega$.

A nonzero summand supplies a rational point with a central translate of
the test argument in $\Omega$. By `siegelSupport` the heights on adjacent
members of each orbit of simple roots differ by a bounded amount.
`orbitPairing` now gives either the desired bound or a large orbit whose
insertion preserves the unsigned coefficient. In the second case each
contributing rational point of the larger parabolic belongs to the smaller
one, again by `siegelSupport`. The lemma `rationalKernel_eq_of_support`
then identifies their rational sums by indicators on the ambient group.
The signs differ by a factor of $-1$, so pairing the indices gives zero,
contrary to the hypothesis.
