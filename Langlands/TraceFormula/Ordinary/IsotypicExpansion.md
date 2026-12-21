# Character expansion of a selected trace

The passage from (4.3) to (4.4) of Arthur, *The invariant trace formula II.
Global theory*, JAMS 1 (1988), pp. 516–517, collects traces into characters.
This module derives the Hilbert space calculation for one summand in that
passage. The choice of spectral classes and the trace class estimate are
inputs to the calculation.

A `TraceTerm` consists of a strongly continuous unitary representation
$\rho$ of a group $H$ and a commuting unitary $U$. Its isotypic parts are
indexed by their actual closed subspaces. For each part, `model` chooses
a pointed irreducible copy generating it. Since equivalent irreducibles
generate the same isotypic part, `classOf` is injective. The coefficient
$b(\pi)$ is the trace of the induced operator on the corresponding
multiplicity space, extended by zero to classes outside this image.
It is defined independently of the selection and the test function.

Given a set $s$ of unitary classes, `compression` compresses $\rho(f)U$
to the closed span of the parts with class in $s$. The measure is Borel
and finite on compact sets, $H$ has second countable topology and $f$ is
continuous and compactly supported. If this compression is trace class,
`TraceTerm.expansion` proves

$$
\operatorname{tr}\bigl(P_s\rho(f)U|_{P_s E}\bigr)
  = \sum_{\pi\in s} b(\pi)\,\operatorname{tr}\pi(f).
$$

The sum is a `HasSum` over the subtype of selected classes and hence
absolutely convergent in $\mathbb C$. For each nonzero coefficient in
this sum, $\pi(f)$ is trace class. The proof splits the trace over the
pairwise orthogonal parts of the closed span, uses
`UnitaryModel.isotypicTrace_eq` on each part, then reindexes along the
injection into $s$. Any class missed by this injection has zero coefficient.
