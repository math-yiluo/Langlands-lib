# From the radial identity to the rank-one trace criterion

Write $S_b$ for the normalized `heightSection` at parabolic height $b$ and
$L$ for `sliceEllipticAction` in the prescribed directions.
`HasEllipticRadialPart` is the identity
$$
 L(S_{p(t)}\psi)(g)=S_{p(t)}(L\psi)(g)+\frac{d^2}{dt^2}(S_{p(t)}\psi)(g)
$$
for every automorphic $\psi$ on the given parabolic quotient with smooth
sections along $p$. It is a condition on the operator and the height path.
In particular the coefficient one on the derivative fixes a scale for
this path.

`canonicalTraceClass_of_ellipticRadialPart` assumes a single simple relative
root, maximal compact intersections in the standard Levis, an adapted frame,
and the identity for the norm-one projection of that frame at the minimal
parabolic. The path is the coroot line with affine coordinate
$\omega(T_0)+t\omega(v)$ for a direction positive on the simple roots.
The theorem also takes `InducedFormSmoothStatement` and
`HeightSectionAutomorphyStatement` as hypotheses.

The proof chooses the common weight of `exists_eigenrow_radialL2Bound`
before choosing the level. Each represented eigenrow has an automorphic
minimal constant term $\psi$. The height automorphy hypothesis supplies the
inducing forms of `RankOneHeightCriterion`. The ambient equation from
`ConstantTermElliptic` gives $L\psi=s\psi$. Since the normalized section
commutes with scalar multiplication, the radial identity now gives the
required equation for every real $t$, hence eventually at positive infinity.
Together with the two ray estimates this proves the hypotheses of
`canonicalTraceClass_of_rankOneHeightEquation`.
