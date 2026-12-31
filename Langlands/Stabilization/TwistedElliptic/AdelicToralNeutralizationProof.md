# Toral neutralization with prescribed archimedean specializations

`adelicToralNeutralization` proves `AdelicToralNeutralizationStatement`. Let $C$ be the simply connected semisimple group, $j:T\to C$ the maximal torus inclusion, $s$ the ambient cochain and $d$ the toral two-cocycle. The compatibility and lifting assumptions supply an inner action up to the factors $j(d)$. Given a locally constant cochain $k_0$ satisfying the neutralization equation at infinity, the theorem constructs a locally constant cochain $k$ satisfying it over the geometric adeles and having exactly the prescribed infinite specializations.

## Projected equations

Use the evaluations of `ToralEvaluation` at every place $p$ and every conjugate embedding indexed by $g\in\operatorname{Gal}(\bar F/F)$. By `ToralLifts` the action of a lifted conjugation specializes to the automorphism $B_p(g,h)$ given by a local toral lift of the projection of $s_h$. The projection of $j(d_{h,l})$ is denoted by $V_p(g,h,l)$. At an index $g$, global Galois action by $h$ shifts the next projection to $gh$. Consequently the equation to solve for the projected cochain $f_p(h,g)$ is
$$
f_p(h,g) B_p(g,h)\big(f_p(l,gh)\big) V_p(g,h,l)=f_p(hl,g).
$$
The projections must also be equivariant for the local Galois group acting on the left of $g$ via the decomposition homomorphism.

## Construction and descent

`good_solution` in `ToralGood` gives a toral cochain solving the equation at almost all finite places. It uses the positive-degree vanishing for unramified integral coefficients and interpolation at a finite splitting level. Mapping this cochain through $j$ works because the projected inner actions fix the torus pointwise. In `almost_all` this supplies one adelic reference cochain.

At the remaining finite places use `ToralData.finite_place` from `ToralLocal`. There the discrepancy of the local toral lifts from the given factor set is central. It admits a primitive by passage to an anisotropic maximal torus over the completion. Correcting by the inverse lifts and extending over cosets gives the equivariant family at that place. At every infinite place use the entire projection family of $k_0$. The prescribed infinite equalities imply the projected equations by `ev_of_infinity` and `specialize`.

`cochain_glue` from `ToralInterpolation` interpolates these families because they differ from the reference family at only finitely many places. Equality at all infinite projections gives the asserted equality of infinite specializations by `infinity_of_ev`. For each pair of arguments use the original cover and toral lift to produce the global lifted conjugation. Its equation holds after every projection by construction, hence globally by `ev_ext`.

The argument uses the image condition on the homomorphism from $C$ and the kernel-centrality hypothesis to control products of lifts. Once the toral lifts and the compatibility equation are supplied, the proof needs no further use of reductivity of the ambient group or membership of $s$ in the indicated subgroup.
