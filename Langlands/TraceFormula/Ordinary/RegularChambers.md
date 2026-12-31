# A regular representative for normalized chambers

In the passage from global operators to normalized local weights in
Arthur, *A stable trace formula I. General expansions*, §3, pp. 47–49,
the spectral identities involve integration over unitary twists. To take
chamber limits it is convenient to have a family at every twist. This
module gives a measure-theoretic choice of representative for that purpose.

For a `ParabolicFactorization` `T`, `RegularDomain` specifies a measurable
conull set for each inducing label and Levi inclusion. On that set all
matrix coefficients satisfy the family condition simultaneously.
`regularDomain_nonempty` applies the almost-everywhere regularity field of
`T`, enlarging the exceptional set to a measurable null set.

`RegularDomain.restrict` keeps the global operators at every twist. It
retains the normalized operators on the chosen sets and uses zero on their
complements. The regularity hypotheses survive by almost-everywhere
equality. `family_all` uses the constant zero family on the exceptional set.
This extension makes no assertion about normalization identities there.

`localRealization` transports a local realization to the new factorization.
The intertwining witnesses work unchanged because they use the global
operators. For induction in stages the proof pulls the conull set back by
the measure-preserving join of twist parameters and applies the product
measure almost-everywhere lemma. This gives precisely the two successive
almost-everywhere quantifiers needed to reuse the old identity.
