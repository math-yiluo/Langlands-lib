# Passing from the auxiliary elliptic comparison to all unit tests

`sharpRemoval` proves the step of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, volume II, X.8.1, pp. 1242–1243, from
(5)–(8) to (4).

On a pure tensor decompose both sides by the global sharp characters using
`sharpDiscrete` and `sharpFamily`. For each character choose its auxiliary
place and enlarge the level by this place. The enlarged level remains large.
The two insertion formulas replace the projected terms by their enlarged
versions. By `sharpAuxiliary` the new factor belongs to the indicated local
set, so `RestrictedAt` gives equality on the chosen adelic lift. Both
comparisons with the lifts are independent of representatives. This proves
equality term by term and hence on the original tensor.

For a general test apply `PureDensity.traceAt_zero` to the difference of the
two semi-finite combinations. At the compact types supplied by `PureDensity`,
only finitely many indices are visible at the fixed infinitesimal character.
The trace on these tests is a finite linear combination of evaluations of
their character vectors, continuous in the product topology. Its closed
kernel contains the pure vectors by the preceding argument. Thus it contains
the closure of their span, in particular the vector of the given test.
