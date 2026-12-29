# Descent of a comparison of quotient tori

`conjugate_fixed` shows that equivariance on geometric points implies
Galois invariance of a geometric isomorphism of tori. It evaluates the
conjugated map at $\sigma(a)$ and uses faithfulness for split tori.
`conjHom_eq` compares the conjugation in `FixedTate` with the descent
conjugation by their equations on test schemes, evaluated on the identity.
`invariant_iso` converts invariance to compatibility with the descent
data and applies `Descent.GaloisHom.iso`. Together these steps prove
`descent_iso`.

Suppose $e$ compares the new and old coinvariant tori and its point map
is carried by $x^{-1}$. If $x^{-1}\sigma(x)$ carries the old torus to
itself with quotient action $r$, then

$$ r(\sigma(e(a)))=e(\sigma(a)). $$

To see this, `carries_discrepancy` lifts $a$ through the new conorm. On
the full torus the two conjugations agree by cancellation of $\sigma(x)$,
and injectivity of the old embedding identifies the resulting points.
Taking conorms gives the formula.

If a geometric isomorphism $u$ from a prescribed torus has the same
discrepancy, the two equations imply equivariance of $u^{-1}e$ by
injectivity of $u$. `comparison_iso` descends this composite and records
its compatibility with $u$ and $e$ after base change.
