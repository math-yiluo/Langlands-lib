# Paired tests for finitely many twist orbits

Use the split diagonal torus of $\mathrm{SL}_2(F)$ and the coordinates of
`SLTwoDiagonalSynthesis`. For a fixed central restriction, let $T$ denote
the compact-unit character labels and write $P=T\times\mathbb T^{\mathrm{Unit}}$.
Suppose $J_t:P\to\mathbb C$ is smooth in the circle variable on each
orbit and vanishes for labels outside a finite set $S\subset T$.

`orbitLift` is a section of diagonal evaluation on these data.
For every $\rho\in S$, synthesize $J_t(\rho,\cdot)$ on the left and
the constant function $1$ on the right, both on the orbit with label
$\rho$. Enumerate $S$ by `Fin` and form the sum of these paired tests,
conjugating the second factor in `TensorSum.eval`. This construction also
allows $S=\varnothing$.

## Two-variable image

For invariant probabilities on the circle and the quotient of the units,
`eval_orbitLift` gives the full image

$$
  K((\tau,z),(\sigma,w))=\mathbf 1_{\tau=\sigma}\,J_t(\tau,z).
$$

Indeed `character_synthesize` forces both labels to equal the index
of the summand. When $\tau$ lies outside $S$, the sum and the claimed
value both vanish. In particular `sumSpectral_orbitLift` returns $J_t$
on the diagonal. The displayed formula fixes a particular extension of
these diagonal data, constant in the second twist variable.

For closed central subgroup and continuous character, with weakly regular
invariant probability on the compact quotient,
`sumOrbital_orbitLift_congr` gives pointwise independence from the choice
of finite supporting set. The two **full** images agree by the formula
for $K$, so `sumOrbital_congr` applies. This argument gives no uniqueness
of the group diagonal for arbitrary extensions of $J_t$.

## Application to the rank-one correction

`corrected_trace_orbitLift` uses the trivial central subgroup on the
diagonal torus. Assume the geometric expansion of `volumeDistribution`,
integrability of its proper orbital density, and the spectral equality

$$
  J=\mathrm{disc}-\tfrac12\int_P J_t\,dP
$$

with the sum of the orbit probabilities. Use Haar measure $dt$ of mass
one on the diagonal units and the height measure scaled by the inverse
uniformizer step, as in `SLTwoDiagonalCorrection`. For the lift $s$ above,
the theorem proves integrability of $J_t$ and the corrected orbital
density, pointwise vanishing of the corrected proper character, and

$$
  J_{\mathrm{ell}}-\tfrac12\int_{D_{\mathrm{reg}}}
     \bigl(J_D(\gamma)-s(\gamma,\gamma)\bigr)\,dt(\gamma)
     =\mathrm{disc}.
$$

Here $J_D$ denotes `volumeOrbital`. This follows by applying
`corrected_trace` to the diagonal equality and evaluating the torus
index by `CompactTorus.index_one`. The conclusion concerns this choice
of $K$. Identification with a prescribed full two-variable weighted
character would require a comparison off the spectral diagonal as well.
