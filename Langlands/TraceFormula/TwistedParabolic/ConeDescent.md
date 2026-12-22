# Descent of translated cone factors

Let $L_I$ collect the orbit weights outside $I$. For a height $H$,
`fixedLevel` is the usual level projection at the roots of $I$ of the
fixed relative height `fixedHeight`. It lies in the fixed relative
subspace for that level. Indeed, projection preserves fixed vectors
and subtracts a vector in the span of the corresponding coroots. This
subtraction also preserves $L_I$, so by injectivity on the fixed relative
subspace `fixedLevel` depends only on $L_I H$.

For $I\subseteq J$, the dual cone entry $B(H)_{I,J}$ uses the weights
outside $I$ of the fixed height minus its level projection at $J$.
These are determined by $L_I H$, since $L_J$ uses a subset of those
coordinates. The lower root tests for $\Gamma(H,X)_{I,J}$ are read on
`fixedLevel` at $I$, and its weight tests use $H-X$. Thus `gamma_congr`
requires only agreement at $L_I H$ and $L_I(H-X)$. Both entries vanish
for incomparable endpoints or a strictly reversed inclusion.

`shiftGamma` takes the entry from $J$ to the top with lower height
$H(x)-t$ and second argument $H(x)-H(xz)$. Multiplication on the left
by a rational point of the parabolic at $J$ changes both $H(x)$ and
$H(xz)$ by elements of the span of its coroots. Hence `shiftGamma_mul`
gives invariance under this multiplication. `dual_mul` gives the
corresponding invariance of the dual entry under the rational parabolic
at its lower endpoint. Under `CutoffBoundsStatement`, uniform finiteness
of the support of `shiftGamma` on rational cosets follows from
`finite_translatedTerm` with the two indices equal, since the dual
diagonal entry is one.
