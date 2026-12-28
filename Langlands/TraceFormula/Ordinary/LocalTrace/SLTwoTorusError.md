# Uniform error bound for torus integration in SL₂

Write $v=v(x,y)$ for `volumeWeight` on the height line with measure
$\ell^{-1}\,ds$. Assume that $F$ has ultrametric norm, the height lattice is
$\ell\mathbb Z$ with $\ell>0$, and $dt$ is a left invariant Borel measure
on the diagonal torus giving mass one to the norm-one units. For lattice
$T$ let $a=2|T|/\ell$. The real number `torusError dt ℓ x y T` is the mass
of `torusWindow x y T` minus $a+1-v$. This affine expression is the signed
lattice weight by `truncatedWeight_eq`, after casting to $\mathbb C$.

`integrable_torusCutoff` proves integrability at every such $T$.
`integral_torusCutoff_decomposition` recovers the complex integral as
$a+1-v+E_T$, where $E_T$ is this error. The decomposition itself just
integrates an indicator and unfolds the definition. `torusError_bounds`
proves

$$
0\le E_T\le \max(v-a,0)\le v,
$$

where the last bound is also given by `torusError_le_volumeWeight`.

The proof combines `SLTwoTorusIntegral` with the formula for the length
of the height interval in `volumeWeight_smul_volume`. For ordered endpoints
`integral_torusCutoff_eq` gives the exact signed weight. For reversed
endpoints `point_gap` shows that their difference in lattice units is
$v-a$, a positive integer. Thus the affine expression is nonpositive.
The window has mass between zero and one by `measure_torusWindow_le_one`,
which gives both integrability and the stated bounds in this case.
For fixed $x,y$, `eventually_torusError_eq_zero` uses eventual ordering
along the positive regular region filter. The uniform bound gives a
majorant independent of $T$ for use with absolutely integrable orbital
densities weighted by $v$.
