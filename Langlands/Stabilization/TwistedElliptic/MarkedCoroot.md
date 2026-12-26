# The coroot condition for the two marked character lattices

For a torus $i:S\to G$ in a connected reductive group,
`MarkedCharacters.annihilator` is the subgroup of $X_F(S)$ consisting of
characters whose base changes pair to zero with every absolute coroot in
`GeometricRoot.pairs`. `Extends` is the inclusion of this subgroup in the
image of restriction from $G$. All pairings here take values in $\mathbb Z$.

The argument uses the coroot orbits and projections of Labesse (2004),
II.4, pp. 493–495, and the ellipticity condition on the torus of IV.3,
pp. 516–519. These give two applications of the same extension property
in the comparison of character lattices for the split conorm.

## Ambient coroots

Write $T$ for the marked torus, $r:T_{\rm sc}\to T$ for its map from the
simply connected cover and $j:U_{\rm sc}\to T_{\rm sc}$ for the fixed
torus. For $\chi\in X_F(T)^{\theta_T}$, the pullback $r^*\chi$ is invariant
under $\theta_{\rm sc}$ by the intertwining relation `r_twist_geom`.
Ellipticity makes $U_{\rm sc}$ anisotropic. Hence $j^*r^*\chi=0$ by
`IsAnisotropic.rationalCharacter_eq_zero_of_isTorus`.

Take an absolute coroot and lift it to $y\in X_*(T_{\rm sc})$ using
`OrbitProperties`. Its orbit sum factors through $j$. Composing this
sum with $r^*\chi$ thus gives zero. Invariance makes each summand of the
composite equal to the same endomorphism of the geometric multiplicative
group. With $d$ the positive orbit length, `gmEndEquiv` therefore gives
$$
 d\langle\chi,r_*y\rangle=0.
$$
Cancellation in $\mathbb Z$ proves `coroot_zero` and then
`ambient_annihilator`. This argument only needs the individual finite
orbits provided by `OrbitProperties`.

## Endoscopic coroots

Every rational character of the coinvariant torus pulls back to an
invariant rational character of $T$ by `norm_fixed`. The realization's
root identity exhibits each absolute endoscopic coroot as the projection
of some $r_*y$ along $q:T\to T_\theta$. Pairing on $T_\theta$ thus reduces
to pairing with the pullback along $q$, giving `endoscopic_annihilator`.

`ranges_of_annihilators` applies `comparison_of_extensions` to these two
calculations. It proves equality of the marked character images for a
twisted inner form over a number field under `Extends` for the two marked
maximal tori. The extension property itself is a separate hypothesis.
