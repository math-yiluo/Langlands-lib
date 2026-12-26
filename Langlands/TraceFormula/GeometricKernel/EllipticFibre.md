# Proper elliptic orbits and compact centralizer quotients

Let $H=G(\mathbb A)^1$ and $\Gamma=G(F)$ inside $H$. The restriction of
the adelic twist to $H$ is `normOneTwist` and the image of a rational
point $d$ in $H$ is `normOnePoint`. Write $C$ for its full twisted
centralizer in $H$ and $\Lambda=\Gamma\cap C$ for the rational stabilizer.
`mem_normOneCentralizer` compares the two descriptions of the stabilizer
by applying the inclusion into the adelic group to the twisted conjugacy
equation.

For an elliptic coarse selection with compatible based action, the map
\[
 \Lambda\backslash H\longrightarrow G(\mathbb A),\qquad
 x\longmapsto x^{-1}d\theta(x)
\]
is proper at each selected rational $d$. `Data.proper_elliptic_orbit`
applies `EllipticReduction.isCompact_preimage` with a fresh reduction
for each compact subset of the target.

`compactSpace_centralizer_of_proper` lifts the compact fibre over $d$
to a compact subset of $H$. Its representatives lie in $C$ because
$\Lambda$ is contained in $C$. Taking the preimage under the closed
inclusion of $C$ therefore gives a compact set covering
$\Lambda\backslash C$. By `compactDiscreteQuotientHaarRightInvariant`
the Haar measure of $C$ is right invariant. `measures_of_proper` applies
quotient measure existence to $C\backslash H$ and $\Lambda\backslash C$
using this same Haar measure and counting on the rational intersection.
This gives `TwistedGeometricMeasures` without assuming commutativity of
$C$. For any such compatible measures `finite_covolume_of_proper` deduces
finiteness of the rational covolume by compactness and regularity.
