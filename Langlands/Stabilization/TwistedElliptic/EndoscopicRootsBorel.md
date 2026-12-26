# A regular cocharacter whose signs are preserved by the twist

Admissibility of `T` (`QuasiSplitChart.Admissible`) provides a Borel pair of
$G_{\bar F}$ preserved by the twist, whose torus has the same points as $T_{\bar F}$.
`exists_regular_twist` turns this into a cocharacter `ν` of $T_{\bar F}$ that is
regular for $T_{\bar F} \to G_{\bar F}$ and satisfies
$\langle \theta^{-1*}\alpha, \nu\rangle > 0 \iff \langle \alpha, \nu \rangle > 0$ for
every root $\alpha$. This is the positive system needed in `RootOrbit.Twist`.

Proof. `exists_lift_of_range_le` factors a homomorphism through a monomorphism that
contains its points. With it the torus factors through the Borel subgroup `B`, and
`regularCocharacterBorel` gives a regular `ν` whose dynamic parabolic is
represented by `B`. By `StarActionQuasiSplit.mem_roots_iff_of_isRepresentedBy_parabolic_of_comp`
the roots of the torus in `B` are the roots positive on `ν`. The twist at the point `1`
(`L.actionAt 1`, equal to the base-changed twist by `innerIso_one_hom`) preserves the
points of `B`. Lifting it and its inverse through `B` gives an automorphism of `B`
compatible with the twist of the torus. `roots_mem_of_transport_iff` then shows that
the roots in `B`, and the roots of $G_{\bar F}$, are stable under the twist.
