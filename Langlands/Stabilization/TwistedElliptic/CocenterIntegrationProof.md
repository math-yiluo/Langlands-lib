# Adelic integration along the simply connected derived group

The theorem `cocenterIntegration` proves `CocenterIntegrationStatement` of
[GaugeQuotient](GaugeQuotient.md). Let $D$ be the simply connected derived
subgroup of $B$ and $\pi:B\to H$ the fppf quotient onto a torus. Use strip
covolume one on $D$ and connected Tamagawa measures on $B$ and $H$. Write
$j,p$ for the adelic maps. For measurable nonnegative $f,g$, suppose that
$g$ vanishes off the image of $p$ and that
\[
 g(p(b))=\int_{D(\mathbb A_F)} f(j(k)b)\,dk .
\]
Then the integral of $g$ over $H(\mathbb A_F)$ equals that of $f$ over
$B(\mathbb A_F)$. The proof works over a number field in any universe.

## Rational orbits and orders

The kernel identity on all test schemes gives $j(D(\mathbb A_F))=\ker p$.
Write $\Delta,\Gamma,\Lambda$ for the three rational subgroups. In
[CocenterPoints](CocenterPoints.md), `rational_comap` gives the reverse
inclusion needed for $j(\Delta)=\Gamma\cap\ker p$, `rational_lift` gives
$p(\Gamma)=\Lambda\cap\operatorname{im}p$, and `factor` gives
$H(\mathbb A_F)=\Lambda\operatorname{im}p$.

The measures on $B$ and $H$ have the same positive real strip covolume $x$
by `order_eq` in [CocenterAmbient](CocenterAmbient.md). This compares the
ambient class groups via [CocenterComplex](CocenterComplex.md) and the
localization kernels via [CocenterSha](CocenterSha.md) and
[CocenterShaLift](CocenterShaLift.md).

## Matching the strips

A rational character of $B$ restricts trivially to $D$ by semisimplicity.
It therefore kills the full scheme kernel of $\pi$, and fpqc descent gives a
unique character of $H$. Hence pullback identifies the integral character
lattices. Transport a basis of the character lattice of $H$ to $B$. By
naturality of the character logarithm the corresponding strips are $W$ and
$p^{-1}(W)$. In both groups the character lattice is free, so the torsion
factor in `IsCovolume` is one. For any fundamental domain, its intersection
with the respective strip has mass `ENNReal.ofReal x`, since positivity of
$x$ rules out infinite mass in the real-valued formula. The character lattice
of $D$ is zero, so its empty basis gives the whole adelic group as strip.
Thus a rational fundamental domain for $D$ has mass one.

Finally, reductive adelic unimodularity gives right invariance for the three
Haar measures. Apply `integrate_domains` from [CocenterDomains](CocenterDomains.md)
with these masses and the rational orbit identities. It tests the scale on a
measurable domain with prescribed slices over a target domain inside the
adelic image. This accounts for the zero extension in the integral formula.
