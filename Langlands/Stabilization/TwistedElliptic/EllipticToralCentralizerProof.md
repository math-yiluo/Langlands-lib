# Choosing a torus with central rational cocharacters in its centralizer

`ellipticToralCentralizer` proves `EllipticToralCentralizerStatement`. The
argument combines the choice of an anisotropic maximal torus over a number
field with a comparison of cocharacter centralizers on a derived cover.

Write $I$ for the elliptic stable model. Its identity component is assumed
connected reductive, with simply connected derived cover
$C\to D\hookrightarrow I^\circ$. Choose a maximal torus $S\subset C$
using `numberFieldAnisotropicMaximalTorus`. Its anisotropy allows us to
apply `StableModel.central_of_commuting_anisotropic` from
`EllipticTorusTransportProof`. This yields the required centrality for
every rational cocharacter in the toral centralizer of $S$.

In that lemma, range containment first gives a factorization through $I$.
Since the source is a split torus, this factors further through $I^\circ$.
Call the resulting cocharacter $\chi$. The image of $S$ in $I^\circ$ lies
in the dynamic centralizer of $\chi$ by symmetry of centralization and
restriction along the inclusion into the ambient group.

Now `TorusResolution.central_of_commuting_cover_torus` implies that
$\chi$ is central in $I^\circ$. The ambient centralizer of the cocharacter
is a closed subgroup containing the image of $I^\circ$ and the twisted
center. By `stableModelGeneration` it contains all of $I$, so the
cocharacter in $I$ is central. It therefore factors through the split
component of $I$ by `IsSplitComponent.exists_factor`. Ellipticity puts
this component in the twisted center of the ambient group, which proves
the asserted centrality.
