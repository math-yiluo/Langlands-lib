# Translation of twisted relative cones

The model is the function $\Gamma_P^R(H,X)$ and its inversion and
addition identities in Labesse–Waldspurger, *La formule des traces
tordue d'après le Friday Morning Seminar* (2012), `1204.2888.tex`,
lines 3235–3247. For the full upper endpoint see lines 11414–11417
and the correction at lines 17403–17404.

## Heights and signs

Fix the generic cocharacter and a `BasedAction` on the simple roots
$\Delta$. Indices $I$ are sets of simple-root orbits. Write $R_I$ for
the corresponding union of roots. `fixedHeight` sends $H$ to the unique
vector $H^*$ in the twist-fixed part of the full coroot space having the
same orbit-weight coordinates. The inverse to the restricted projection
exists by `ProjectionProof.bijective_ker` for the empty index.

For $I\subseteq J$ the entry `gamma H X I J` is
$$
 \prod_{o\in J\setminus I}
 \left(1_{\alpha_o((H^*)_I)>0} -
       1_{\varpi_o^J((H-X)^*)>0}\right).
$$
Here the subscript $I$ denotes `ArthurRelative.levelProjection` for
$R_I$. The root can be chosen anywhere in the orbit. Indeed the projected
vector is fixed, so invariance of the pairing gives `rootValue_orbit`.
For the second test subtract the projection for $R_J$ from the fixed
vector. The difference is fixed and lies in the coroot span for $R_J$.
The subsystem weight there equals the full weight, hence the orbit mean,
and the subsystem weight kills the removed projection. This proves
`weightValue_orbit`. Both inequalities are strict.

Write $B(H)$ for `dual H`. It multiplies the weight tests over
$J\setminus I$ with sign $(-1)^{|J\setminus I|}$. The analogous unsigned
root product is `ConeMatrices.primal (rootTest H)`. Both matrices and
$\Gamma$ vanish unless $I\subseteq J$. By `primal_mul_signedDual`, their
product at heights $H$ and $H-X$ expands $\Gamma$ over the intermediate
indices. `dual_top` recovers the existing `tauHat` with the sign of
`exponent` at $J$ equal to the full orbit set.

## Cancellation and translation

Each factor in the orbit product occurs once per root of the orbit in
the ordinary product at fixed heights. Thus the nonzero loci coincide
(`gamma_ne_zero_iff`), although a negative factor repeated an even number
of times changes the sign comparison. `gamma_support` transfers the
ordinary root bound with a sum over **ordinary** roots on the right.

At $X=0$ ordinary cancellation on a strict interval follows by passing
to the root pairing, applying `tauTauHat_sum_eq_sigma`, then
`sigma_self_eq_zero`. Hence some orbit has equal tests on every strict
interval. This proves `agreement`, so the finite matrix identities give
$$
 \Gamma(H,0)=1,\qquad B(H)\Gamma(H,X)=B(H-X),\qquad
 \Gamma(H,X)\Gamma(H-X,Y)=\Gamma(H,X+Y).
$$
`tauHat_sub` is the full upper column of the middle equality. All these
identities are over the integers and hold for arbitrary heights, including
points on walls.
