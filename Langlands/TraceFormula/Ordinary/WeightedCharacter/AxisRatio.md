# Opposite normalizing factors along the imaginary axis

In the proof of Proposition 2.3 on p. 8 of J. Arthur, *Canonical
normalization of weighted characters and a transfer conjecture*
(1998), the product for $r_{Q|\bar Q}$ is compared to the one for a
fixed $P$. Roots whose sign changes contribute a quotient of opposite
factors. The function $d_Q$ is the product of the normalized half shifts
of these quotients. The common factor from $P$ is independent of $Q$.

## The quotient

Write $z=it$ for the rank-one imaginary coordinate, with the sign of
the coordinate fixed for both factors. `IsOppositePair r s` requires that
$r,s$ be meromorphic at every point of the imaginary axis and that $r$
be a nonzero meromorphic germ at each such point. It requires
$$
 s(iu)=\overline{r(iu)}
$$
for $u$ in a sufficiently small punctured real neighborhood of each $t$.
This is the restriction of Arthur's adjoint relation
$r_{-\alpha}(\pi_\lambda)=\overline{r_\alpha(\pi_{-\bar\lambda})}$
to imaginary parameters. Values of individual factors at isolated
singularities do not determine the germ.

`axisRatio` applies meromorphic normalization on the axis to the
pointwise quotient $r/s$. The first part of `AxisRatioStatement` says
that the result is complex analytic at every $it$, has modulus one
there, and agrees with the ordinary quotient on a punctured **complex**
neighborhood of $it$. At points where both factors are analytic and
$s(it)\ne0$ it agrees at the point itself. Thus the normalization
specifies values even at common zeros and poles.

## The half shifts

Take any real normed space $V$, a finite index set $A$, and continuous
linear coordinates $\ell_\alpha:V\to\mathbb R$. For each $\alpha\in A$
let $q_\alpha$ denote the preceding analytic quotient. `shiftProduct`
is the function
$$
  (x,y)\longmapsto
  \prod_{\alpha\in A}
  \frac{q_\alpha\bigl(i(\ell_\alpha(x)+\ell_\alpha(y)/2)\bigr)}
       {q_\alpha\bigl(i\ell_\alpha(x)\bigr)}.
$$
The second part asserts joint real analyticity at every pair, modulus
one everywhere, and value one when $y=0$. For $d_Q$ the indices are
the reduced roots in $\Sigma_Q^r\cap\Sigma_{\bar P}^r$, and $x,y$
parametrize the imaginary twist and displacement respectively.

This isolates the one-variable meromorphic argument and finite product
in Arthur's proof. Meromorphy and the adjoint relation are hypotheses.
The assertion does not include a weighted limit or the construction of
the normalizing factors from representations.
