# Compact profiles detected by evaluation of induced sections

This is an internal finiteness argument for the fixed-radius regrouping of Arthur, *A stable trace formula I. General expansions and stabilisation*, §3, pp. 47–49, (3.14)–(3.15). It treats the full discrete support before central projection.

For a discrete component and a Hecke bound on the inducing group, `DiscreteComponent.Visible` asks for a nonzero vector fixed by the finite level whose orbit under the infinite compact has all its scalar coefficients in the prescribed finite-dimensional space. The compact actions use the canonical projection onto the norm-one subgroup. The scalar tests here are algebraic linear forms.

`finite_visible` assumes `FiniteProfiles` for the trace terms of the component at this radius. Each nonzero collected coefficient occurs in some term. A unitary equivalence transports the vector to the corresponding isotypic part in that term. Restricting continuous linear forms to the copy gives the required compact coefficient bound there. The finite-profile theorem for orthogonal isotypic parts gives finitely many possibilities in each term, and there are only finitely many terms.

For sections induced along $i$, `InducingSections.ProfileBound` imposes finite invariance and the archimedean coefficient bound on scalar left translates of one test by $x^{-1}i(k)x$ for all evaluation points $x$ in a prescribed set. The bound can be used simultaneously for every model with the same inducing map.

`InducingSections.visible` assumes that the integrated test maps into the subspace of sections and that evaluation on the given set separates them. The ambient measure is left invariant and finite on compacts. A nonzero output has nonzero evaluation somewhere in the set. Linear relations on left translates of the test hold on the translated output. Interpolation in the finite-dimensional coefficient space gives finite linear relations on the compact orbit, which pass through evaluation because the sections are stable. Covariance turns them into the corresponding relations on the inducing vector. This argument requires no continuity of evaluation in the Hilbert norm.
