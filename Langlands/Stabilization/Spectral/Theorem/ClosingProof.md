# Geometric recovery and induction by dimension

`closing` proves `ClosingStatement`, following Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, volume II, X.8.5, p. 1247.

For a single situation apply `spectralStabilization`. Retain the summed
and pair identities. Its last conclusion gives vanishing of the regrouped
geometric difference on all tests with the level units. The identification
of the geometric systems allows `orbitalCoefficients` to apply at each
level with the given independence on isolating tests. This recovers the
individual orbital coefficients on the remaining locus and the equality
of class distributions everywhere.

Apply this implication by well-founded induction on the dimension of
the smooth group. Each member of the family receives the global identities
for members of smaller dimension in the premise supplying its inputs.
Finally, for a covered geometric system, choose the realizing situation
for each occurrence. Transport the equality of class distributions along
the equality of the system and index. This gives VI.5.4, whose restriction
to exceptional parameters gives the last conclusion.
