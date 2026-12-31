# A polynomial bound for the span of coroot section values

`IsCuspidalFaceTerm` selects the unnormalized constant term on a standard face
of a represented discrete eigenrow at a given level and spectral parameter.
All its strict subface terms must vanish.

`polynomial_coroot_sections` assumes an adapted frame, a coroot basis giving
`CorootHeightEquation`, `InducingRadialStatement`, the specified Iwasawa and
maximal compact hypotheses, and canonical discrete trace class on the Levi.
At fixed compact open level inside the chosen compact, it bounds the dimension
of a single space of functions on the adelic group containing the normalized
sections at **all** relative heights of these terms for $|s|\le R$, $R\ge 1$.
The bound has the form $C R^k$.

The proof chooses an untwisted realization of the inducing action. The Levi
trace hypothesis gives Hilbert–Schmidt tests, hence discreteness and a
polynomial count of the low eigenblocks. The adapted frame gives density of
the smooth eigenblocks. The radial hypothesis produces a Hilbert-valued
solution fixed by the finite level. By `corootSection_linear_profile`, pairing
with any Hilbert vector produces a scalar function in the finite-dimensional
relative mode space of the row. This space is translation invariant and
`exists_relative_growth` supplies common rates $r_j$ for both signs of each
basis direction. The radial range theorem thus places every value in the
low eigenblocks at cutoff

$$s+\sum_j r_j^2 \ \le\ (1+\sum_j r_j^2) R.$$

Mapping this subspace to functions by the linear extension of the section
model gives the asserted bound, since the multiplier of $R$ is independent
of the row. This internal argument controls the span of the values. A bound
on the joint scalar height dependence is a separate issue.
