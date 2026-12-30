# Transport between rational origins on the endoscopic central form

`endoscopicStableTransport_of_specialMeasure` proves
`EndoscopicStableTransportReductionStatement`. The argument applies the
rational comparison of `SpecialMeasureStatement` twice at one special point.
The sign comparison uses the actual adjoint automorphisms at the endpoints.

## One special point for both charts

Write $H$ for the endoscopic group, $z$ for the central cocycle, and $p,q$
for the coordinates of the two rational origins. They satisfy
$\sigma(p)=z_\sigma p$ and $\sigma(q)=z_\sigma q$. At $p$ the rational
automorphism acts geometrically by conjugation by $p$. Equality on geometric
points gives equality of group morphisms over the algebraic closure since
the group is smooth. Thus the unit in this twisted chart maps to $p$ in the
untwisted quasi-split chart with group isomorphism the identity. The inner
form cochains are $u_\sigma=1$ and $z_\sigma$. The chart at $q$ has the same
cochains.

Ellipticity at the first unit supplies a Borel pair preserved by conjugation
by $p$. In this untwisted chart the stable subgroup $I_p$ equals $J_p$.
Indeed `specialCentre` gives one inclusion. For the reverse inclusion,
`QuasiSplitChart.J_eq` expresses $J_p$ using the connected centralizer and
the torus of this pair. The connected centralizer lies in $I_p$. By
`PreservedPairCentre.pair_centralizes` the conjugation acts trivially on the
torus. Maximality then puts $p$ in that torus, whose points therefore lie in
$I_p$ by `StableGroupTorus.torus_mem_stablePoints`.

The Galois action carries $I_p$ to $I_{\sigma(p)}=I_p$ because central
translation preserves the stable subgroup. Also
$p\sigma(p)^{-1}=z_\sigma^{-1}$ belongs to the center of $J_p$, since
central points belong to the torus. This proves the semi-special condition.
Choose $x$ witnessing stable conjugacy, so $x^{-1}px=q$ and
$x\sigma(x)^{-1}\in I_p$. The transporters $1$ at the first unit and $x$
at the second both give the point $p$. Their translated cochains lie in
$I_p$, hence in $J_p$, fix $p$ under conjugation and act on $I_p$ by inner
automorphisms. They have the required defect and give special pairs in the
two charts.

## Comparison on the same quotient

Use `connectedEnlargement` to choose one stable model, torus resolution and
enlargement at $p$. Admissibility depends on the inner form through its two
cochains. Consequently the special spaces in the two charts are
definitionally equal. The same is true of the orbit conditions defining the
Tamagawa measure once the inner model is carried over with its group and
isomorphism unchanged. In `same_measure` the very same topology and measure
therefore work for both charts.

Apply the assumed special measure theorem to obtain this volume and the two
measure-preserving homeomorphisms to it, using the given normalized volumes
on the original cosets. Compose the first homeomorphism with the inverse of
the second. The endpoint clause of `AtRational` and `adelicCosetEndpoint`
identify each coset endpoint with its chart's endpoint on the special space.
By `specialSpaceStatement` any representative $y$ of the common special
coset satisfies both transporter equations. Their left sides are
$y j(\phi(\delta))\theta_1(y)^{-1}$ for the two respective endpoints
$\delta$, and the right side is the same diagonal image of $p$. Cancelling
and using injectivity of the closed inclusion $j$ identifies the two
$\phi(\delta)$, exactly the endpoints in the central form. Only the common
special quotient needs a representative. The original sheaf cosets require
no global adelic lifts.

## Signs

Let $a,b$ be the endpoints in the charts at $p,q$, respectively. Equality
in the central form means $bq=ap$ over the geometric adeles. The element
$pq^{-1}$ descends to a rational point $t$ because the central twists
cancel. Injectivity of scalar extension gives $b=at$ with $t$ embedded
diagonally. On geometric points, $\operatorname{Int}(t)$ composed with the
adjoint automorphism at $q$ is the automorphism at $p$. This equality of
morphisms persists after extension to every completion. Thus the two local
endpoint adjoint actions are equal, since
$\operatorname{Int}(at)=\operatorname{Int}(a)\operatorname{Int}(t)$.

The preserved-pair condition and the full fixed subgroup depend only on this
adjoint morphism. Their equality identifies the neutral groups and both
local sign predicates. Hence the global predicates `OrbitalSign.HasSign`
agree, and applying the same choice function gives equal signs, including
its default case.
