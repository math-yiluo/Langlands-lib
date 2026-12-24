# Fixed-parabolic factorization on induced sections

In Arthur, *A stable trace formula I*, §3, p. 48, the fixed-parabolic
product $r_Q\mu_Q$ occurs on outside fixed vectors. Its comparison with
the half shifts of (3.7) on p. 42 is at the level of weighted values.
The implementation uses the scalar calculation of `ParabolicCorrection`,
based on Arthur, *Canonical normalization of weighted characters and a
transfer conjecture*, §2, pp. 4–7.

`ScalarChange` from $b$ to $c$ gives a smooth scalar family $d$ with
$d_Q b_Q=c_Q$ near zero. Its face limits are one at the inducing Levi
and zero at the other Levis. For a global chamber operator $J$ whose
matrix coefficients form smooth families, `Operators.adjusted` uses
$d_Q J_Q$ when the change exists. Otherwise, or when the smoothness
condition fails, it keeps $J$. In the first case the new matrix
coefficients are products of smooth families agreeing across walls.
`Operators.inner_split` expresses their weighted values as sums of
induced weights of $J$ multiplied by the face limits of $d$. Only the
original weight remains. This proves `induced_adjusted` in all cases.

`fixedRatios` takes a full negative shift times the relative Plancherel
half shift on roots reversed from the reference chamber. For the same
partial functions as in `outsideChambers`, `partial_change` constructs
the change to the opposite half shifts at regular points. The full shifts
are analytic there and equal one at zero. `ae_change` uses the common
regular set of the relevant roots on the relative axis.

`ParabolicFactorization` assumes the fixed-parabolic product on outside
fixed vectors and smooth chamber families of all matrix coefficients
almost everywhere. `chambers` keeps the normalized operators and adjusts
the global operators. Thus it gives the half-shift germ on those vectors,
while `globalWeights` identifies the weighted global operator on the
entire section space at every parameter. The identification of the
fixed-parabolic product with the actual intertwining operators is an
input to this reduction.
