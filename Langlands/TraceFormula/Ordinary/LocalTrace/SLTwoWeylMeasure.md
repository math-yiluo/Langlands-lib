# Split Weyl integration on SL₂

Let $F$ be a nontrivially normed locally compact ultrametric field,
$G=\mathrm{SL}_2(F)$ and $M$ its diagonal torus. Give $G$ Haar measure $dg$
and $M$ Haar measure $dt$ normalized to mass one on the elements with first
entry of norm one. Use a sigma-finite measure $dq$ on $G/M$ satisfying
`IsWeilQuotient` for these measures. Let $E$ be `ellipticSet`, the set of
matrices whose characteristic polynomial has no root over $F$.

`splitWeylMeasure` on $M\times G/M$ is
$|\operatorname{discriminant}(\gamma)|_F\,dt(\gamma)\,dq(q)$, with the Haar
normalization of the absolute value. Under the map
$P(\gamma,q)=q\gamma q^{-1}$, computed using any representative of the coset,
`map_splitWeylMeasure` proves

$$P_*\bigl(|\operatorname{discriminant}(\gamma)|_F\,dt\,dq\bigr)
   = 2\,dg|_{G\setminus E}.$$

The proof compares nonnegative measurable integrals. Choose additive Haar
measure $\mu$ and let $c$ be the scalar from `gaussMeasure_eq`. On the group
side `map_traceCell` replaces $dg$ by $c\,dt\,d\mu(a)\,d\mu(z)$. The
condition of lying outside $E$ becomes $z\in\mathrm{splitTraces}$ by the
trace coordinate specification and `notMem_ellipticSet_iff_trace`. Tonelli
moves this trace integral to the outside. On the conjugation side,
`gaussQuotient_measure` replaces $dq$ by the image of $c\,d\mu(x)\,d\mu(y)$.
Now `lintegral_gauss_split` gives exactly twice the group integral in these
coordinates, with the common scalar $c$.

For complex $dg$-integrable $\psi$, `weylIntegral` concludes

$$\int_G\psi\,dg=\int_E\psi\,dg+\frac12\int_M
 |\operatorname{discriminant}(\gamma)|_F
 \int_{G/M}\psi(P(\gamma,q))\,dq(q)\,dt(\gamma).$$

Indeed the pushforward identity gives integrability of the pullback for the
weighted measure. Moving the finite density into the integrand gives product
integrability, so Fubini applies. Dividing by two and adding the elliptic
integral yields the formula. `ordinaryWeylFamily` specializes this result to
the fields and measures quantified in `IsOrdinaryWeylFamily`.
