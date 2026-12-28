# Geometric factors of a rational transporter

These are geometric point versions of the cover and torus factorizations
used in Labesse, *Stable twisted trace formula: elliptic terms* (2004),
IV.2, pp. 513–514. They allow the obstruction calculation to take place
on diagonal points. The ambient factorization follows from
`geometricCoverFactorization` since the centre lies in the maximal torus.

For the stable factorization take a point of $I_q$. Its image in the
enlargement belongs to the enlarged stable group by the defining base
change of the stable model and the restriction of the enlarged stable
group. Specialize `Enlargement.local_stable_lift` over the algebraic
closure using a rational point of the covering scheme. The residue after
removing the stable lift centralizes the enlarged stable group. Both
factors come from the original group, so cancellation of the inclusion
shows that the original residue centralizes the stable model. In
particular it centralizes the subgroup defining the resolution torus.
Thus it belongs to the maximal torus by `TorusResolution.centralizes`,
and its image belongs to the enlarged stable torus by intersection.
Commutation lets us write the cover factor first.

`diagonal_of_map` generalizes the closed immersion argument of
`Enlargement.mem_I_of_widePoint` in `CriterionProduct`. The geometric
adele ring is nonzero. Evaluating at a prime shows that the geometric
point belongs to the image of the closed immersion. Lift it over the
algebraic closure and cancel the immersion to identify the original
adelic point with its diagonal.
