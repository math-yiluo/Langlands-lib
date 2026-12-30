# Constructing the fixed-subgroup diagram

`resolutionConjugacy` proves `ResolutionConjugacyStatement`.

For a torus resolution $R$ and an automorphism $\alpha$ of the ambient
reductive group, `HasFixedData` groups three hypotheses.

* A Borel pair containing the geometric torus of $R$ is preserved.
* The toral centralizer $S$ is the intersection of $T$ with the subgroup
  fixed by $\alpha$.
* Every closed subtorus of $T_{sc}$ whose composite into $G$ has image in
  $S$ is anisotropic.

`FixedCover.restrict` descends stability of the ambient torus from the
algebraic closure. Restricting the automorphism gives $u$ on $T$. The
construction of the lift to the simply connected derived cover and the
restriction to the preimage torus follow `EndoscopicTorusModelProof`.
Uniqueness of the two inverse lifts follows by cancellation through the
central isogeny. The resulting automorphism $w$ of $T_{sc}$ satisfies
$rw=ur$ by the defining square of the resolution.

The fixed subgroup of $w$ is closed representable. After extension to the
algebraic closure it is a split torus by `fixedCoverTorus`, so it is a
torus over the original field. `HasFixedData.diagram` combines this with
`FixedDiagram.exists_of_fixed` to project both tori to their respective
quotients by the fixed subgroups.

`d_eq_of_conjugation` assumes these data for two resolutions of subgroups
of the same reductive group, anisotropy of the two stable covering tori,
and geometric conjugacy of the two ambient tori intertwining the two
ambient actions on those tori. `ambientPairLift` gives a geometric
lift with Galois correction. Cancelling the second torus inclusion gives
intertwining of the restricted actions. Hence `FixedDiagram.d_eq` gives
equality of the two cokernel orders. This is a sufficient condition for
the comparison in Labesse IV.1.3.
