# Forward square integrability in rank one

`rankOneSplitProfile` is the minimal constant term at `rankOneBoundaryPoint`
multiplied by the square root of the modular density. The parameter is the
single coroot coordinate. The boundary point depends continuously on this
coordinate by the continuous chart for the positive split component. The
density is continuous by its exponential formula. Thus a continuous constant
term gives a continuous profile.

`memLp_rankOneSplitProfile_of_truncation` starts with a locally bounded,
measurable, rationally invariant function representing an $L^2$ vector on
the norm-one quotient and having continuous constant term. Assume that a
truncation parameter gives a canonical projection and a disjoint minimal
cutoff. For almost every norm-one Levi and compact pair, the profile $p$
satisfies
$$
  \int_0^\infty |p(a+bt)|^2\,dt < \infty
  \qquad(a\in\mathbb R,\ b>0).
$$

This internal consequence of truncation uses `unfold_tail_pairing` on the
diagonal. The resulting integrable cutoff product on the minimal parabolic
quotient satisfies `integrable_splitDensityProfile`. The relative simple
roots form a singleton, so the coroot coordinates with Lebesgue measure are
measure-preservingly equivalent to the real line. Above the weight of the
truncation parameter the cutoff is one. The norm of the product with density
therefore agrees there with $|p|^2$. Translating and scaling the integrable
function proves integrability at infinity. Continuity supplies local
integrability on the closed half-line.

For `RepresentsEigenrow.memLp_boundaryProfile` a multiple of the given
positive direction exceeds both the projection and disjointness thresholds.
The representative supplies the quotient vector and local boundedness, and
constant term automorphy gives continuity. Positivity of the fundamental
weight on the direction proves the slope condition. This establishes the
forward part of `HasRadialL2Bound` for `rankOneBoundaryProfile`. The
weighted estimate in the opposite direction is a separate condition.
