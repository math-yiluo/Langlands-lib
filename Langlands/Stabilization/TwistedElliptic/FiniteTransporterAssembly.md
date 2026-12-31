# Assembly of a changed admissible point

`realize_finite_cycle` combines the torus lift, stable neutralization and
ambient equation under the two arithmetic hypotheses. In the notation of
[FiniteTransporterAlgebra](FiniteTransporterAlgebra.md), take $t'=ta$,
$y=t'\pi(E)$ and $X'=\operatorname{Ad}(t')E$. Then $y=\pi(X')t'$,
which is the order required by `Enlargement.Factorization`. The new
cochains are $k'$ and $sr$, with $U,z,b$ unchanged. The projected ambient
equation gives the discrepancy identity. The old point in the reversed
order is $t\pi(E_0)$, so equality at infinity follows from the chosen
components of $a$ and $E$.

For admissibility one can keep any descent witness of the original point.
Indeed, the stable cover and the stable torus both map into the enlarged
stable subgroup. Remove their original factors on the right of the
corrected discrepancy and multiply by their new factors. Membership in
that subgroup persists, which proves `admissible_of_same_b`.

The stable and ambient equations give the first two components of the new
triple. Multiplicativity of the quotient on $t'=ta$ gives the third. In
particular the resulting triple is exactly the product by the given cycle.
