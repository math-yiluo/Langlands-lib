# Two minimal Levi walls and the regular signed length

Suppose there is exactly one orbit on relative simple roots. For a
regular class with nontrivial centralizer parameter space,
`nonempty_rankOnePair` proves that two distinct rational classes of
minimal Levi type determine opposite walls, and that their linear parts
give a coordinate on the parameter space. Other linear parts, if present,
vanish. The proof uses the identification of the homogeneous parameter
region with zero. Only the empty type can supply a nonempty complement,
so the bijection with rational Levi classes shows that for every nonzero
vector $v$ there is a minimal wall whose linear part is positive on $v$.
The wall may depend on $v$. The compact support theorem at
one sufficiently deep parameter now gives `AffineCuts.exists_oppositePair`.

Fix such a pair. Write $b_+,b_-$ for the levels of its two walls, $r<0$
for the slope of the left form in the right coordinate, and $c>0$ for the
Haar factor in this coordinate. `FlagMeasures.rankOneLength` is

$$ c (b_+ - b_-/r). $$

`eventually_heightWeight_eq_rankOneLength` identifies the height weight
at trivial character with this signed length. It uses the interval
integral and the support bound on a singleton. The depth threshold is
uniform in all adelic arguments because the compact set supporting the
density may depend on the argument. The levels may have either sign.

Both levels change by the orbit weight of the displacement in the
truncation parameter, directly from their definitions by projected
heights. Thus the signed length is defined at every parameter and has
constant slope $c(1-1/r)>0$ in this weight, independently of the
adelic argument. This internal calculation provides an affine weight
for the regular nontrivial parameter space in twisted rank one.
