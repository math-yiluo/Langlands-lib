# Additive coordinates for diagonal Haar measure

For a nontrivially normed locally compact field $F$, `haarScale` is the
normalized absolute value $|x|_F$ in the extended nonnegative reals.
Its value on a unit is the Haar scaling character `distribHaarChar` of the
additive group. In particular `lintegral_mul_field` gives

$$\int_F f(xy)\,d\mu(y)=|x|_F^{-1}\int_F f(y)\,d\mu(y)$$

for $x\ne 0$, additive Haar measure $\mu$ and measurable nonnegative $f$.
This follows from `map_mul_left_eq_inv_distribHaarChar`. The scale uses the
Haar normalization even when the given field norm has a different exponent.

Suppose further that $F$ is ultrametric. For Haar measure $dt$ on the diagonal
torus in $\mathrm{SL}_2(F)$, `exists_lintegral_diagonal` gives a finite
nonnegative constant $k$ independent of the measurable nonnegative test $f$ with

$$\int f(t)\,dt=k\int_F |x|_F^{-1}f(\operatorname{torusParameter}(x))\,d\mu(x).$$

Here `torusParameter` is $\operatorname{diag}(x,x^{-1})$ off the null singleton
$\{0\}$. The proof applies `UnitConjugation.unitHaarDensity` to the open
embedding of $F^\times$ into $F$. It transports the resulting Haar measure by
`diagonalEquiv`, uses Haar uniqueness to obtain the comparison factor and
removes the restriction to nonzero elements using the absence of atoms.
