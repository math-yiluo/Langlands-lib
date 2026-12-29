# Diagonal factors after stable translation

`Enlargement.Factorization.Diagonal` asks that the four adelic factors
$X,t,k_\sigma,s_\sigma$ all come from points over the algebraic closure.
This condition keeps track of the geometric errors in the change of base
point for a rational prenorm in Labesse, *Stable twisted trace formula,
elliptic terms*, IV.2.1, p. 513.

`exists_diagonal` applies to any constant transporter $w$. After removing
the central part $b_\sigma$ of its discrepancy, the remainder is both
geometric and in the enlarged stable group. By
`Enlargement.mem_I_of_widePoint` the geometric point belongs to the
original stable group. Choose its two factors as functions of that
point using `RationalGeometric.stable_factor`, so that local constancy
follows from local constancy of the remainder. The two factors of $w$
come from `RationalGeometric.ambient_factor`.

For diagonal factors, `ambient_inner` and `stable_inner` realize the
lifted conjugations by diagonal elements on the covers. Indeed a geometric
conjugator lifts over the algebraic closure modulo the appropriate
centralizer by `RationalGeometric.geometric_lift`. The difference acts
trivially. In each defect equation, all terms other than the image of the
defect are thus diagonal. A closed inclusion reflects diagonal membership
by `RationalGeometric.diagonal_of_map`. This proves `stable_defect` and
`ambient_defect`. The quotient coordinate is trivial by direct projection.

Finally `RationalPrenormData.diagonal_factors` applies these constructions
to the constant point $i'(k)w$ for any geometric stable element $k$.
Its left coset is unchanged by the inclusion property of the enlargement.
`specialSpaceStatement` identifies the coset of $w$ with a point of
trivial class and supplies the transporter condition at $i'(k)w$.
Independence of factorization from `transporterClassStatement` gives
triviality for the chosen diagonal factorization.
