# The total Weil cycle at a splitting field

`TorusClass.AtLevel.transfer` is a homomorphism from the integral cycles
of `MarkedChains` to the adelic class group `T₀.R.ClassH0` of an elliptic
endoscopic torus. It combines the two cochain formulas of `WeilTransfer`
and `PairTateCocycle` at a common finite level.

Write $S=T_{\rm sc}$, $T=V$ and $f=vr:S\to T$. Fix a finite Galois
extension $E/F$ splitting both tori, a normalized idele-class
two-cocycle $c$, a homomorphism $p:W\to\Gamma_F$ and a homomorphism
$q:W\to c.\mathrm{Extension}$ whose projection equals the restriction
of $p$ to $E$. `finiteLattice` identifies geometric cocharacters with
cocharacters over $E$. It respects $f_*$ and sends the right action
by $w$ to the action by the inverse of the projection of $q(w)$.

For a total cycle $z=(\sum_w[w,x_w],y)$ the equation in $X_*(T)$ is

$$
\sum_w (p(w)^{-1}x_w-x_w)+ f_*y=0.
$$

Write $P$ for the Tate one-cochain and $B$ for the transfer sum of a
bar, both evaluated in the respective geometric adelic class groups.
The triple defining `transferCycle` is

$$
\left(1,\ P_S(y),\ \prod_w B_T(q(w),x_w)\right).
$$

* The finite norm kills each difference in the cycle equation, so
  $f_*Ny=0$ by `norm_vertex`. The cocharacter $Ny$ is invariant.
  `vertex_zero` uses `Elliptic.fixed_kernel_zero` with the identity
  isomorphisms to conclude that $Ny=0$. Thus `one_boundary` gives
  the cocycle equation for $P_S(y)$, and `one_lc` gives local constancy.
* Put $b=\prod_w B_T(q(w),x_w)$. The identity `barValue_action`
  multiplies over all bars to give
  $\sigma b/b=P_T(f_*y)(\sigma)$ by the cycle equation. The abstract
  calculation `WeilChain.on_cycle` proves this by checking two
  homomorphisms on bars and vertices. Naturality `one_map` identifies
  the right side with the image of $P_S(y)(\sigma)$.

These are the two nontrivial total cocycle conditions in `TotalZero`.
Both coordinates are multiplicative in the cycle, so composing with
the quotient map gives `transfer`. The construction does not require
surjectivity of $q$ or selection of the fundamental class. It concerns
one splitting level and makes no assertion here about the image of the
homomorphism or its behavior under changes of level.
