# Pointwise decay on the split torus of SL₂

Let $s$ be the positive logarithmic step, $L(t)=|H(t)|/s$ and $d(t)$ the difference of the two diagonal entries of $t$. `orbitalLoss` is
$$
 B(t)=1+\max(0,-\log\|d(t)\|/s).
$$
Use normalized torus Haar measure and a compatible Weil quotient measure as in `SLTwoOrbitalPairing`. For a Cartan Schwartz test $f$ and real weight $w$ with $|w|\le 1+\texttt{scaledWidth}$, `norm_singleOrbital_le` proves
$$
 |O_w f(t)| \le C\,p_{r+3}(f) B(t)(1+L(t))^{-r}
$$
for every natural number $r$. Here $p_j$ is `groupSeminorm` of order $j$, and `orbitalBound` is $C=\mathrm{vol}(K)\sum_{n\ge0}(n+1)^{-2}$ for the integral subgroup $K$. For continuous weights `integrable_orbit_integrand` proves absolute convergence at each regular $t$. At coincident eigenvalues the discriminant factor makes the normalized expression zero under the total integral convention.

## Proof

This estimate applies the quotient volume calculation of `SLTwoWidthVolume` to a single orbit. By `discriminant_eq_neg_gap_sq` the normalizing square root is the normalized absolute value of $d(t)$. If the conjugate is at Cartan level $n$, the diagonal cutoff contains $t$, so $L(t)\le n$. By `width_le_log_div` the quotient width is at most $ns-\log\|d(t)\|$, whence $|w|\le B(t)(n+1)$.

For $d(t)\ne 0$, multiplying the radial decay of order two by the normalizing square root gives `orbitalMajorant`. The level $n$ subset of the quotient lies inside the width bound above. If nonempty, the bounding set has measure $\mathrm{vol}(K)|\varpi^{-n}/d(t)|_{\mathrm{norm}}$ by `sliceMeasure_width_volume` and `eq_sliceMeasure`. Its two scale factors cancel against the discriminant square root and the radial coefficient. Summation over the level map gives `integral_orbitalMajorant_le`. Finally `norm_groupSchwartz_le` at order $r+3$ supplies the order-two majorant after paying one power for the width and $r$ for decay in $L$.
