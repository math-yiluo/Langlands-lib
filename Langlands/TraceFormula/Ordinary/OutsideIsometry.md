# Isometries of the outside coefficient polynomial

This is a geometric consequence of the chamber limit in Arthur, *A stable
trace formula I. General expansions*, §3, (3.8), used to compare outside
coefficients for different choices of inducing data. Consider a real
linear isometry \(\phi:E\to F\). The target root set is the image of the
source root set. The two arrangements and their specified Levi subspaces
are assumed to satisfy the root and Levi hypotheses of the chamber limit.

`point` maps the model \(a\cap L^\perp\) of the Levi quotient into
\(\phi(a)\cap\phi(L)^\perp\). `coord_map` shows that the pairing with a
restricted root is unchanged. The subsystem for \(\phi(L)\) consists
precisely of the images of the roots in the subsystem for \(L\).

The adjoint restriction along \(\phi\) recovers the original root set
from its image, since the roots are nonzero. `wall_sum_map` uses the
chamber correspondence and `theta_up` of `GMFamilyRootRestriction` to
reindex the sum defining \(c_M\). The parameter paired with a restricted
root pulls back to its original value. The factors in each chamber
monomial therefore agree, including those set to zero by the chamber
condition. `approach_map` shows that regular directions at the origin
remain regular. Uniqueness of the limit proves `wall_map`.

Finally `polynomial_map` reindexes subsets of the active roots by their
images and applies `wall_map` inside the subsystem. For any scalar slopes
that agree under the root correspondence, the two coefficient polynomials
agree at corresponding quotient parameters. The proof needs this
agreement only on the selected root set \(P\).
