# A rational elliptic obstruction to the special prenorm condition

`PairExpansionUnitaryExampleStatement` asks for a connected reductive group
$G/\mathbb Q$, a twisting automorphism $\theta$, a quasi-split chart, and a
twisted inner form $D$ in that chart. The identity point must be
quasi-semisimple and elliptic for the twist, the twist must satisfy
`SplitRegular`, and the point must have no special prenorm for $D$.
The second conjunct denies the universal elliptic prenorm condition in
universe zero.

The final conjunct has five hypotheses. They are the homogeneous measure,
orbital sign, orbital Poisson, special measure and special comparison
statements in universe zero. Together they imply the negation of
`PairExpansionStatement` in the same universe in the presence of the
obstruction. The statement makes no unconditional claim that the expansion
is false.

This is an internal test of the Library formulation of the elliptic pair
expansion in Labesse, *Stable twisted trace formula, elliptic terms* (2004),
Theorem V.3.2. The proposed construction uses the unitary group of a
four-dimensional Hermitian form over the fourth cyclotomic field and the
criterion in `PairExpansionUnitaryStatement`. The intended implication uses
`rationalExpansion`, `ellipticIndex` and `specialPairs` to discharge three
inputs of that criterion. The summability needed for the implication is part
of the proposed expansion itself.
