# A geometric test for the twist of the ratio lift

For a transport of the marked spaces along $e$, fix a lift of the geometric
torus map in the sense of [EndoscopicTransport](EndoscopicTransport.md).
The function `geometricRatio` assigns to a fixed cocharacter $\nu'$ on
the target simply connected side the value
$$
 \kappa(\nu)/\kappa'(\nu'),
$$
using a matching source fixed cocharacter $\nu$. Here $\kappa,\kappa'$
are the geometric points of the two indices.

`exists_matching_source` supplies $\nu$. The comparison on the covering tori
intertwines their twists. To see this on cocharacters, push to the full
torus and use the two compatibility equations from
[MarkedFrameReduction](MarkedFrameReduction.md) together with injectivity
of the covering map on cocharacters. Pull $\nu'$ back along the covering
torus isomorphism and factor the resulting fixed cocharacter through the
source fixed torus.

`EndoscopicTorus.splitsAt_fixed` shows that an arithmetic level splitting
the covering torus also splits its connected fixed subtorus. After base
change the closed inclusion into the split torus gives a diagonalizable
presentation by [the closed subgroup theorem](../../GroupScheme/Torus/MultiplicativeTypeSubgroups.md).
A [diagonalizable torus is split](../../GroupScheme/Torus/RelativeDiagonalizableSplit.md).
Thus `RatioLift.fixed` applies at every absolute level under consideration.
Taking the inverse to pass from the lift to its cycle yields `ratioClass_fixed`,
which identifies the [fixed restriction](MarkedFixedRestriction.md) of
the ratio class with `geometricRatio` at each target cocharacter. In
particular this value is independent of the choice of geometric lift and
of the auxiliary finite level.

Under the two ambient markings, agreement at the target and a common Weil
projection, `fixed_ratio_iff_twist` now identifies equality of the marked
class's fixed restriction with this geometric quotient with the existence
of an alignment matching the source twist to the target twist translated
by a [ratio lift](RatioLift.md), up to an ambient central element. It uses
extensionality on the target lattice and `fixedRestriction_eq_iff_twist`.
This compares the twists alone.
