# Detecting stable support by cuspidal tests

`StableTraceBasisStatement` gives the fixed-expansion step in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
volume II, X.5.5, Corollary (ii), pp. 1213–1214. In that application one
first fixes $V$ and projects to $(\nu,c^V)$. The statement here applies to
any orthogonal basis $Q$ with the following data at $V$.

For a test $f$, the character in position $j$ has value $L_f(Q_j)$.
These values must vanish on the zero test. On a nonzero product with
unit factors outside $V$ they must equal the product of the local
values $d_{j,u}(h_u)$ over $V$ and the infinite places. `StableFactors`
means that each such local value vanishes whenever the corresponding
factor is stably null, on precisely these displayed nonzero products.
The family of coefficients must have finite support among characters
visible at each fixed pair of compact types.

A Levi class $b$ indexes the intended product of local Levi spaces, with
level increasing from the ambient group toward smaller Levi spaces.
`CuspLifts` records two hypotheses on sets of tests attached to the classes.

* At fixed $b$ and central character, the tests realize the pairings
  $\langle x,Q_j\rangle$ for arbitrary $x$ in the inner product space.
  This is the input from cuspidal separation on the invariant part of the
  Levi, after lifting by the constant term.
* For a cuspidal test $t$ at $b$ and a central translation $r$, there are
  tests $f,g$ whose difference of character vectors lies in `nullSpan`,
  the finite linear span of vectors obtained on stably null products.
  On $b$, $f$ has values $\chi_j(r)L_t(Q_j)$ and $g$ kills the indices
  failing `StableFactors`. Both tests kill all other classes at the same
  or greater level. These conditions encode the effect of translation
  and stable projection on constant terms. They allow unrestricted
  contributions from lower levels.

Under these hypotheses the trace is stable at $V$ if and only if each
index with nonzero coefficient has `StableFactors`. The central group
can be common to all classes since characters are compared only within
one class. The result assumes the lifts and product identities. It does
not construct the local endoscopic basis or prove that the displayed
local factors exhaust any larger local test space.
