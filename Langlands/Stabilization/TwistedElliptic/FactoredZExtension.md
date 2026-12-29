# A central isogeny through a given z-extension

Let $G$ be a group scheme over a field $k$ and let $p:H\to G$ be a
[z-extension](../../GroupScheme/ZExtension.md). In particular $H$ and $G$ are
connected reductive groups, the derived group of $H$ is simply connected, and
$p$ is an fppf quotient by a central induced torus.

`HasseFinite.ZExtensionFactorizationStatement` asserts that there exist a group
scheme $A$ over $k$, a central isogeny $m:A\to G$ and a homomorphism $r:A\to H$
such that $p\circ r=m$. The isogeny is finite, faithfully flat and locally of
finite presentation, and its full scheme-theoretic kernel is central.

This is an internal comparison for Hasse kernels. A lift through $m$ also gives
a lift through $p$ by composition with $r$. The factorization reflects the
different roles of the derived groups and central tori. A central surjection
induces a central isogeny on derived groups, and a surjection of tori admits a
section after multiplication on the target by a positive integer. See
[the derived map](../../GroupScheme/CentralSurjection/DerivedMap.md) and
[isogeny sections of tori](../../GroupScheme/Torus/SurjectionIsogenySectionStatement.md).
