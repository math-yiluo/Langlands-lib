# Finite support of the induced test over the rationals

For the upper Borel of $\mathrm{SL}_2$ over $\mathbb Q$, `sectionVisible`
consists of pairs of a radius and a supported discrete torus class on
which a fixed norm-one test has nonzero induced action for at least one
real twist. `finite_sectionVisible` proves this set is finite. Using
nonvanishing of the operator itself lets this bound apply when another
operator is inserted into the trace.

The underlying argument in `finite_profile_support` applies to profiles
$a(p,x)$ lying in a fixed finite-dimensional space of complex functions
on a set $K$. Suppose that for each $k$ there are only finitely many
$p$ such that $a(p,x)(k)$ is nonzero for some $x$. Choose a finite set
of point evaluations spanning all the point evaluations on this space.
Outside the finite union of their exceptional sets, evaluation at
$a(p,x)$ kills this span in the dual space for every $x$. Thus the
profiles vanish identically there.

`finite_operator_support` applies this twice to compact kernel entries.
`row_mem` and `column_mem` give the required finite spaces from the two
translation conditions. The second application includes the column
index in the auxiliary parameter $x$. A zero kernel acts by zero by
`operator_apply`.

For `finite_normalizedOp`, each fixed entry is a twisted torus transform
by `kernel_eq_integral_entryTest`. Its test belongs to the ordinary
space by `smooth_torusEntry` and `rational_ordinary`. Therefore
`finite_rationalVisible` gives the pointwise finiteness hypothesis.
The result passes to inducing sections by lifting the norm-one test,
restricting the operator by `principalOp_val`, and applying
`discreteSections_action` with the Haar scaling factor. This derives a
support bound for pairing the outside coefficients in Arthur,
*A stable trace formula I. General expansions*, §3, (3.7)–(3.10),
in this rational split case.
