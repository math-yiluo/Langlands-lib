# Radial coefficient equations for maximal parabolics

For an inducing parabolic $Y$, write $B_Y$ for restriction to the norm-one Levi times the compact subgroup. `HasInducingRadialExpansion` expresses a profile in the form

$$
p(y,t)=\sum_{r\in R} e^{-rt}\sum_{k=0}^m
   \frac{t^k}{k!} B_Y(a_{r,k})(y)
$$

for every $y$ and every real $t$. The set $R$ of complex rates is finite. The coefficients are inducing forms invariant on the right under the given finite level. They vanish for $k>m$. For spectral value $s$ and the elliptic operator $L$ associated with the frame projected to the norm-one tangent space, they satisfy

$$
L a_{r,k}=(s+r^2)a_{r,k}-2r a_{r,k+1}+a_{r,k+2}.
$$

## Derivation

`HasRadialFamily.inducing_expansion` uses `HasRadialFamily.exists_recurrence` from `RadialFamilyEquation` to obtain coefficients in the span of the sections along the line. Induction on that span proves the level invariance at every degree. Evaluation on the Levi and compact coordinates gives the expansion of the boundary profile.

`inducing_radial_expansion_of_height_equation` applies this argument at a standard parabolic. It assumes the height equation for the represented row and membership of all its height sections in the inducing forms. Since the finite level maps into the chosen compact, the invariance in the height equation suffices. The identity for `ofStandard_boundaryRestriction` evaluates the section at the product of a Levi point and a compact point. The coroot line with base $b$ and speed $w$ then has constant coordinate $b+wt$.

For the simultaneous compact data from `MaximalFaceSections`, `IsMaximalFaceCompact.exists_frame` applies `MaximalRadialStatement` using the unique relative simple root on each maximal face. It obtains a single adapted frame and a positive speed for each face. Given the corresponding height equation, `IsMaximalFaceCompact.radial_expansion` uses lower constant term vanishing and `CuspidalHeightSectionStatement` to supply the membership hypothesis. The resulting profile is the constant term at `maximalBoundaryPoint` multiplied by the square root of `maximalFaceDensity`. Positivity of the real parts of the rates and elimination of polynomial factors require further arguments.
