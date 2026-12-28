# Cancellation on rational localization fibres

`Kappa.Poisson.empty_fibre` handles the case in Labesse (2004), V.2,
pp. 524–525 where no character matches $\omega$. The argument uses the
full kernel in `PoissonMatchingStatement` and the transport hypothesis
in `PoissonTransportStatement`. Vanishing is asserted for a sum over a
localization fibre. Individual rational orbital integrals can contribute
even in the absence of a matching character.

## Summability

`localization_map` uses exactness to map the rational kernel onto the
adelic orbits with trivial obstruction. The twisting bijection identifies
the fibre through $k$ with the locally trivial kernel at its representative
$r(k)$. In particular this fibre is finite, of size $b(r(k))$.

`rational_summable` takes the compact support of the $\kappa$-integrand
for the trivial character and the averaged test $f^0$. Only finitely many
neutral orbits meet it by compact incidence. If the orbit of the localized
point $l(k)$ misses this support, every translate of $l(k)$ has integrand
of norm zero. That norm equals the norm of $f^0$ at the endpoint of the
translate. Consequently the ordinary orbital integrand at $r(k)$ vanishes
everywhere. Thus the rational summands are supported in a finite union of
finite fibres, justifying subsequent regrouping.

## Comparing ordinary orbital integrals

When $\omega$ is trivial on the stable stabilizer at $r(j)$,
`phase_eq` makes $\omega(a)$ independent of the transporter $a$ from
$l(j)$ to a point $c$ of its orbit. Indeed two choices differ by a
stabilizer element, by composition and inversion of translations. The
function `phase` chooses a transporter and is used only where one exists.

Suppose $l(j)$ translates to $l(k)$ by $u$ and both stabilizers are in
the kernel of $\omega$. Integrate the phase from $l(j)$ times the test
at the endpoint against the common orbit measure. `integral_phase` pulls
back this integral along the measurable embedding of a rational orbit
quotient. At $j$ it gives the ordinary orbital integral $O_j$. At $k$
the phase at a translate by $a$ is $\omega(ua)$, so it gives
$\omega(u)O_k$. Hence `orbital_transport` proves $O_j=\omega(u)O_k$.

The sign is invariant along this same translation. Also, the sizes of
the two localization fibres agree because the orbits agree. In `tau_eq`
the volume identity at both representatives then gives equal covolumes
by cancellation of the common positive fibre size and the nonzero index.

## The sum on each fibre

By contraposition of matching, some adelic point with trivial image in
the class group has nontrivial character value. Apply transport to that
point on each fibre. In the first case every stabilizer has nontrivial
restriction of $\omega$, and the vanishing convention applies term by
term. In the second case the supplied permutation multiplies every signed
summand by the same $w\ne 1$ by the preceding comparisons. Reindexing
therefore gives $S=wS$ for the fibre sum, so $S=0$ (`tsum_cancel` and
`fibre_zero`). Summing over neutral orbits proves `HasSum` with value zero.
