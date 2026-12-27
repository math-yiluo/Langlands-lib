# Twisted conjugation in a connected enlargement

`enlargementTwistedConjugation` proves `EnlargementTwistedConjugationStatement`
from `SpecialSpaceInputs`. This is a consequence of the central enlargement
in Labesse, *Stable twisted trace formula, elliptic terms*, §IV.2, pp. 513–514.
Write \(j:G^*\to H\) for the original subgroup, \(i:I_1\to H\) for the
enlarged stable subgroup and \(\theta_H\) for the extended twist.

Over \(B=\overline F\otimes_F\mathbb A_F\), let \(Q\) be the diagonal image
of \(q\) in \(H(B)\). The identity `Enlargement.stable_mul_constant` in
`CriterionStableTranslate` gives \(i(c)Q=Q\theta_H(i(c))\) for
\(c\in I_1(B)\). Left multiplication by \(i(c)^{-1}\) gives the first claim.

The second claim follows from a calculation on arbitrary test schemes.
Given \(x\in H(U)\) and \(y\in G^*(U)\), `Enlargement.local_factors` in
`CriterionOriginal` gives an fppf cover on which \(x=zj(g)\), with \(z\)
in the added central torus. Pulling back all the points to that cover,
`Enlargement.twistedConjugate_mem_range` uses `onCenter` and `onGroup` to give
\[
 x^{-1}j(y)\theta_H(x)
 = j(g)^{-1}z^{-1}j(y)zj(\theta^*(g))
 = j(g^{-1}y\theta^*(g)).
\]
Since \(j\) is a closed immersion, it is a monomorphism. Membership in
its image therefore descends by `SubgroupFunctor.mem_range_of_comp_mem_range`.
Taking \(U=\operatorname{Spec} B\) and \(y\) the diagonal image of \(q\)
gives the required membership for every \(x\in H(B)\).
