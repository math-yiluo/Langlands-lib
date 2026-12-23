# Mixed cone coefficients below a twisted parabolic

`Adelic.intervalCoefficient` combines the ordinary root cutoff from a finite
set of simple roots $Q$ to the roots $\Delta_I$ of a union of orbits with the
signed dual cutoff from $I$ to $J$ in `TwistedParabolic.OrbitCones`.
This internal coefficient allows a variable upper parabolic in the
orbit-pairing argument. Write $W_o$ for the orbit weight and $L_J$ for
`fixedLevel` at $J$. On $Q\subseteq\Delta_I$, $I\subseteq J$, it is

$$
 a(Q,I,J;v)=\tau_Q^{\Delta_I}(v)
 \prod_{o\in J\setminus I}(-\mathbf 1_{W_o(v)>W_o(L_Jv)}).
$$

It vanishes outside these inclusions. `norm_intervalCoefficient_le` bounds
its complex norm by one. At the full set of orbits, `intervalCoefficient_top`
recovers `relativeCoefficient` multiplied by the alternating sign.

`intervalCoefficient_active` extracts the strict root inequalities on
$\Delta_I\setminus Q$ at the ordinary projection $v_Q$. It also gives
$W_o(v)\ge W_o(L_Jv)$ for every $o$ outside $I$, using equality outside
$J$. If an orbit $o\in J\setminus I$ passes its strict weight test,
`dual_insert_neg` factors out the value $-1$ for that orbit. If the orbit
also avoids $Q$ and all its roots are positive at $v_Q$, inserting it
preserves the ordinary cutoff and the inclusion test. Thus
`intervalCoefficient_insert` gives opposite coefficients, even when both
vanish.

## Pairing under a bound on upper fixed heights

For $v=H-p$ suppose the roots in $Q$ are positive at $H-T_1$, their
relative weights for $Q$ are nonpositive at $v$, and $|W_o(L_Jv)|\le C$
for all orbits, with $C\ge0$. `intervalPairing` first applies
`OrbitPairingProof.levi_root_lower` to bound the roots of each active Levi
below at $H$, independently of $Q$ and $J$.

Suppose also that successive roots in each orbit differ at $H$ by at most
$d$ in absolute value and some coefficient is nonzero. Outside its index
$I$ the weights at $v$ are at least $-C$. The lemma
`OrbitPairingProof.large_orbit` gives either a uniform bound $B$ on all
absolute simple root values at $H$, or an orbit $o$ avoiding $Q$ and a scale
$t\ge\max(1,t_0)$ with roots at least $t$ on $o$ and all absolute root
values for simple roots bounded by $Bt$. In the latter case $W_o(v)>C$,
so $o$ belongs to $J$ and passes its strict weight test. Its projected
roots are positive. Insertion therefore pairs every index omitting $o$
with one of opposite coefficient. The constants do not depend on $J$.
