# The integrated conjugation identity before polynomial continuation

`Data.weightedTerm` is the normalized integral of `reducedDiagonal` for a
single twisted parabolic $J$, including the top parabolic. It uses the
same comparison constant $c_J$ and fiber measure as the
[weighted correction](WeightedCorrection.md). Denote this term by
$W_J^t(f,z,s)$, with the character understood.

`Data.weightedSum` assumes the fixed-pair condition, transport by the
based action and a continuous unitary character trivial on the rational
points and the canonical split subgroup. For every sufficiently deep $t$,
all adelic tests $f$, all translations $z$ and either the full set or any
coarse class $s$, the geometric quotient diagonal is integrable and

$$
 J_s^t(f)=W_{\mathrm{top}}^t(f,z,s),\qquad
 J_s^t(f^z)=\omega(z)\left(J_s^t(f)+C_s(f,z,t)\right),
$$

where $f^z(g)=f(zg\theta(z)^{-1})$ and $C_s$ sums the proper weighted
terms. The positivity threshold is independent of the character, test,
translation and class. The identity concerns actual integrals and uses
no polynomial continuation hypothesis.

## Proof

First `quotientDiagonal_mk` identifies the quotient diagonal on each
representative at **every** parameter. The dual cone entry in the top
column is a sign times the strict cutoff. Its invariance gives rational
parabolic invariance of the cutoff after canceling that sign. The cutoff
bounds give measurability, local boundedness, central invariance and local
finiteness. Parabolic descent for the centrally averaged test supplies the
kernel properties required by `diagonalDescent`.

Use the common threshold from `weightedRelative`. Unfolding each
intermediate diagonal now gives integrability on the norm-one rational
quotient with integral $W_J^t(f,z,s)$. At the top, the intermediate
diagonal is exactly the original diagonal. Transport along the canonical
norm-one quotient isomorphism gives integrability and the first equality.
For the conjugated test, compose the same isomorphism with right translation
by $z$. The resulting measure-preserving change of variables gives the
character times the sum of the intermediate diagonals by
`diagonal_conjugate_eq_sum`. Integrate the finite sum and separate the
top index to obtain the second equality.
