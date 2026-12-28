# The integrated torus comparison for SL₂

Let $M$ be the diagonal torus of $G=\mathrm{SL}_2(F)$ with $F$ an
ultrametric normed field. Assume that the height lattice is $\ell\mathbb Z$
with $\ell>0$ and the left invariant Borel measure $dt$ on $M$ assigns
mass one to the norm-one units. For $q=(q_1,q_2)\in(G/M)^2$ take
representatives $g_i$ of $q_i$. The weight `orbitalCutoff dt T q` is

$$
 U_T(q)=\int_M u(g_1 t g_2^{-1},T)\,dt,
$$

where $u$ is the actual Cartan cutoff from `SLTwoTruncation`. Write $v(q)$
for `orbitalWeight` of the volume weight with height measure $\ell^{-1}ds$.

Take a measure space $\Omega$ with a topology whose open sets are measurable,
a continuous $p:\Omega\to (G/M)^2$ and a complex density $f$. Assume $f$
and $f(v\circ p)$ are integrable. `orbitalCutoff_hasConstantTerm` proves
integrability of $f(U_T\circ p)$ at each lattice parameter and gives its
integral the following asymptotic along `regionFilter` for $0<\delta\le2$.

$$
 \int f(U_T\circ p) = \frac{2T}{\ell}\int f +
 \left(\int f-\int f(v\circ p)\right)+o(1).
$$

This is a consequence of the exact identity in `SLTwoTorusError` and the
continuity in `SLTwoTorusQuotient`. The real error $E_T$ is between zero
and $v$. For fixed $z\in\Omega$ it is eventually zero at $p(z)$.
`integral_torusError_tendsto` applies dominated convergence to
$f(z)E_T(p(z))$ using $|f(z)v(p(z))|$. This argument also works when the
orbital pairs range over a noncompact set. Since the root is $T\mapsto 2T$,
all the indicated regularity parameters select the nonnegative half-line
by `regionFilter_eq_one`. Hence $|T|=T$ there. Integrating the remaining
affine expression gives the displayed asymptotic with `affineWeight` as
witness to `HasConstantTerm`.
