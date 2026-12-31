# Central Schwartz tests in Cartan coordinates for SL₂

Let $F$ be a locally compact nontrivially normed ultrametric field,
$G=\mathrm{SL}_2(F)$, and $\pi$ a `Uniformizer`. Write $n(x)$ for the
least natural number indexing a Cartan ball containing $x$, as in
`SLTwoRadialIntegral`. We use the length $n(x)$ and the weight
$w(x)=|\pi^{n(x)}|_F$ with normalized additive Haar modulus.

`Uniformizer.GroupSchwartz` specializes `CentralSchwartz` to these two
functions and the center of $G$. For a circle-valued character $\zeta$
the relation is $f(zx)=\zeta(z)^{-1}f(x)$. The continuous seminorms
`groupSeminorm` are the restrictions of `Space.seminorm`. In particular,
for each natural $r$, `norm_groupSchwartz_le` gives

$$
|f(x)| \le p_r(f)\, w(x) (1+n(x))^{-r}.
$$

This choice of weights comes from the field factor and the polynomial
decay in the two radial majorants of `SLTwoRadialIntegral`. This module
makes no comparison with the spherical function.

The Cartan balls are bi-invariant under the integral subgroup. Testing
membership at every radius gives bi-invariance of $n$, and openness of
the subgroup gives local constancy. Positivity of the weight follows
from nonvanishing of the Haar scale. The seminorm bound now follows
from `norm_le_of_nu` and continuity of the tests from `Space.continuous`.

For a smooth unitary central character the inclusion of central Hecke
tests is continuous, preserves the underlying functions and has dense
range. The proof applies `NonarchimedeanHecke.denseRange_toCentralSchwartz`.
The center lies in the integral subgroup, and each length sublevel is
contained in the compact Cartan ball indexed by the upper integer
rounding of its bound.
