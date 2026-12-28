# Transport of endoscopic pairs along a frame

Let $t$ and $e$ be the isomorphisms of full and quotient tori in a frame,
and $m$ the equivalence of fixed cocharacter lattices from `MarkedLattice`.
This module proves `Frame.endoPairs` for dual points with
$\kappa(z)=\kappa'(m z)$.

First transport an absolute pair by $t$ and lift the new coroot using
`OrbitProperties`. The reverse operation recovers the root, by uniqueness
of a root with its given character. The pairing of the restricted root with
a fixed cocharacter is unchanged under simultaneous transport. Perfection
of the pairing on the fixed torus and surjectivity of $m$ then preserve all
relations of the form $2\bar\alpha=\bar\beta$. Applying the same argument
to the inverse frame preserves the short and long conditions in both
directions. This accounts for both the scale and the sign in the endoscopic
selection rule.

Pullback by $t^{-1}$ intertwines the character twists, so the minimal periods
agree and the root sums correspond term by term. The quotient square and
injectivity of pullback from the quotient identify the norm roots under
pullback by $e^{-1}$. The projected coroots correspond under $e$. The images
of the norm coroots are their respective periods times these projected
coroots. Consequently `push_injective` identifies the norm coroots under
$m$. Thus the selection test and the whole endoscopic pair transport, and
the inverse frame gives the converse inclusion.
