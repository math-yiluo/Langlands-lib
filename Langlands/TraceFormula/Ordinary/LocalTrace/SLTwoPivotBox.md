# Haar volume with a nonzero pivot

For a nonarchimedean locally compact field $F$, write $K=\mathrm{SL}_2(\mathcal O_F)$
and normalize Haar measure $dt$ on the diagonal torus by giving the units mass one.
For a measurable torus set $S$ and $b,c\in F$, `pivotBox S b c` consists of the matrices
$g$ with $u=g_{00}\ne 0$, $\operatorname{diag}(u,u^{-1})\in S$,
$\|g_{01}\|\le\|b\|$ and $\|g_{10}\|\le\|c\|$. For any Haar measure $dg$ on the group,
`measure_pivotBox_le` proves

$$
dg(\mathrm{pivotBox}(S,b,c))\le dt(S)\,|b|_F\,|c|_F\,dg(K),
$$

where $|\cdot|_F$ is `haarScale`, the modulus of multiplication for additive Haar measure.
The independent bounds on the two entries allow one entry to shrink under a conjugacy constraint.

This estimate follows from `gaussMeasure_eq` and `map_gaussCell`.
Fix additive Haar measure $\mu$. For a pivot in $S$ the two additive coordinates
of `gaussCell` run over the balls of radii $\|cu^{-1}\|$ and $\|bu\|$.
Their product measure is $|b|_F |c|_F\mu(\mathcal O_F)^2$, since the two pivot
factors cancel. A zero radius gives measure zero by the absence of atoms.
Integration over the pivot gives the stated factors times a constant independent of $S,b,c$.
Taking $S$ to be the units and $b=c=1$ identifies the constant with the volume of that box.
Its fourth entry is $(1+g_{01}g_{10})/u$, which has norm at most one.
Thus this last box lies in $K$.
