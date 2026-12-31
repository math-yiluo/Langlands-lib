# Rational cocharacters of a toral centralizer in an elliptic stable model

Let $M$ be an elliptic stable model over a number field $F$, with inclusion
$i:I\hookrightarrow G^*$ into the group of a quasi-split chart. Assume that
$I^\circ$ is connected reductive. Write $d:D\hookrightarrow I^\circ$ for
its derived subgroup and fix a simply connected cover $\pi:C\to D$.
The hypothesis `IsSimplyConnectedDerivedCover d π` includes all three
conditions.

`EllipticToralCentralizerStatement` asserts that there is a maximal $F$-torus
$S\subset C$ with the following property. Every $F$-cocharacter of $G^*$ whose
image lies in $i(I)$ and commutes with the image of $S$ is central in $G^*$.
Both image containment and centralization are conditions on subgroup functors.

This is an internal criterion for the torus choice in the elliptic representative
part of `EndoscopicPairStatement`. It isolates the effect of choosing an
anisotropic maximal torus on the cover. Such a choice should force the relevant
cocharacters to be central in $I$. The ellipticity condition identifies the split
component of $I$ with a twisted split component in $G^*$, giving the required
ambient centrality.
