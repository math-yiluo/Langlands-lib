# One logarithmic offset for the special space

`specialEndpointLog` proves `SpecialEndpointLogStatement` in
[SpecialOrbitalReduction](SpecialOrbitalReduction.md). This is a geometric
input to the averaging argument for the special orbital integral in
J.-P. Labesse, *Stable twisted trace formula: elliptic terms* (2004),
§V.3, pp. 525–526. The connected enlargement comes from §IV.2,
pp. 513–514. The displacement assertion follows from the transporter
equation and the description of the split components on p. 521.

## Comparing two transporters

Suppose $x,b$ transport the adelic points $\delta,\epsilon$ to the same
special point. In the enlarged group write $j$ for the inclusion of the
quasi-split group and $\theta_1$ for the extended twist. Equating the
two transporter formulas gives, for $r=b^{-1}x$,
\[
 j(\phi(\delta))=r^{-1}j(\phi(\epsilon))\theta_1(r).
\]
`Enlargement.IsTransporter.local_conj` applies `local_factors` to $r$.
Over a faithfully flat cover locally of finite presentation of the
geometric adelic test scheme, $r=zj(g)$, with $z$ central and fixed by
$\theta_1$. Its two occurrences cancel. The inclusion $j$ is a
monomorphism and intertwines the twists, so
\[
 \phi(\delta)=g^{-1}\phi(\epsilon)\theta^*(g).
\]

Write $g=\psi(y)$ using `CosetChart.chart_surjective` on this test
scheme. The group chart $\psi$ is also injective. In `chart_injective`
we view the test over the algebraic closure and use the group
isomorphism between the two base changes. If $o$ is the image of the
origin, the space chart is $\phi(t)=\psi(t)o$ and
$\psi(\theta(y))=o\theta^*(\psi(y))o^{-1}$. Substituting both formulas
and cancelling $o$ gives $\delta=y^{-1}\epsilon\theta(y)$ on the cover
by `of_chart_conj`. No global lift of $r$ or adelic conjugator is needed.

## Descent and extension on the character group

Let $X$ be the group of rational characters and let $d\chi=\chi\circ\theta-\chi$.
If $d\chi=0$, applying $\chi$ on the cover cancels the factors involving
$y$. Both the cover and the scalar extension to the geometric adeles are
epimorphisms on the underlying schemes. Thus `fixed_character` gives
$\chi(\delta)=\chi(\epsilon)$ over the original adeles. By naturality
of `characterLog`, evaluated at the identity character of $\mathbb G_m$,
this implies that $f=H_G(\delta)-H_G(\epsilon)$ vanishes on $\ker d$.

`log_displacement` now applies `FixedTorusGeneration.extend`. The
homomorphism $d\chi\mapsto f(\chi)$ on $dX$ extends to a homomorphism
$\ell:X\to\mathbb R$ by divisibility of $\mathbb R$. Consequently
\[
 f(\chi)=\ell(\chi\circ\theta)-\ell(\chi),
 \qquad f=\operatorname{splitDifference}(\theta)(\ell).
\]

If the special space is empty, take offset zero. Otherwise choose any one
endpoint $\epsilon$ and use $H_G(\epsilon)$ as the common offset.
`locallyEverywhere_iff` supplies transporters from descent at every point,
so this choice works across all enlargement orbits. The proof needs no
rational prenorm. Split regularity enters the subsequent recovery of the
central coordinate in `Kappa.proper_centre_mul`.
