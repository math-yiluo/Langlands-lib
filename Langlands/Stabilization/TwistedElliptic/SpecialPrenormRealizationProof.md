# Realization of the real unitary example

`specialPrenormRealization` proves `SpecialPrenormRealizationStatement`.
It constructs the groups, twist, pinned chart and matrix identification
required for the degree-four test in `SpecialPrenormNorm`.

Let $K$ be the algebraic closure of the reals. Use `real_data` to choose the
nonidentity conjugation $\sigma$ and a norm-one fourth root $a$ of $-1$.
On the geometric model $\mathrm{SL}_4$ use the two forms
\[
 P=\operatorname{diag}(1,1,1,-1),\qquad J=\operatorname{antidiag}(1,-1,1,-1).
\]
Both are nonsingular and fixed by $\sigma$. The first is symmetric and the
second alternating. For each form $A$, `exists_duality` constructs the
inverse-transpose automorphism conjugated by $A$. Composing with conjugation
and using `unitary_form` descends the model to a real group. Denote the
resulting groups by $G,H$ and their geometric charts by $e,f$ respectively.

For $G$, `rational_duality` descends the duality for $P$ to an automorphism
$\theta$. Its geometric square acts trivially on points, so
`quasiSemisimple_duality` gives quasi-semisimplicity at the rational identity.
For $H$, `quasiSplit_alternating` gives a quasi-split group by descent of the
upper triangular Borel.

The chart of geometric points sends a coefficient point through the inverse
of `geomEquiv`, then through the geometric chart. It intertwines Galois
action with rational conjugation and respects composition. Hence under
$f^{-1}e$ the two actions have their prescribed matrix expressions in the
same coordinates. The identification with determinant-one matrices follows
from `coord_injective`, `coord_det` and `coord_surjective`. The action of
$\theta$ has the required matrix formula by compatibility with $e$, so
`full_one` gives exactly the full orthogonal fixed subgroup inside
$\mathrm{SL}_4$. Finally `of_forms` constructs the pinned chart and inner
form with the specified cochain value in these coordinates.
