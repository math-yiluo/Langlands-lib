# The endoscopic group, its central form and conorms

Labesse, *Stable twisted trace formula: elliptic terms* (2004),
Definition II.4.3 (p. 495) and §IV.3 (pp. 516–518), passes from the
root datum to a quasi-split group \(H^*\) and twists its space by
the central cocycle \([z]\). We use geometric coordinates throughout
the construction of the space.

## Realizing the root datum

For `T : EndoscopicTorus L` and a dual point \(\bar\kappa\),
`T.Realization` consists of a quasi-split group over \(F\) with the
quotient torus \(T_{\theta^*}\) embedded as a maximal torus. The actual
geometric root and coroot pairs under this embedding must equal
`T.endoPairs` at \(\bar\kappa\). Images under the conorm of central
points of \(G^*\) in the original torus must be central in this group.
`EndoscopicSpaceStatement` asks for existence under the geometric,
orbit and root system conditions of `EndoscopicPair` and `EndoscopicRoots`.
It also asks for an \(F\)-isomorphism between any two such groups
preserving the conorms of these central points. This comparison leaves
the marking on the rest of the torus unrestricted.

For an elliptic pair `E`, `Induces` specifies the value of the geometric
character on each cocharacter via the graph of the Tate map.
Under `GeometricCharacterStatement`, `induces_iff` proves that this
determines exactly `E.kappaBar` by testing on the image of every
cocharacter in the coinvariants. `E.Attachment` includes the geometric
conditions, character and realization. `attachment_exists` combines
the torus, duality, root system and realization statements.

## Descent and rational points

For an attachment `M` and inner form data `D`, `M.space` is the identity
twisted space of \(H^*(\overline F)\). In the marking of `M.H`, the
cocycle `M.z D` is the image of `centralTwist`. Its centrality follows
by taking representatives in the original torus, and the embedding
is Galois equivariant. The descent action in these coordinates is

\[
  p\longmapsto [z_\sigma]^{-1}\sigma(p).
\]

The module proves the action laws, local constancy in \(\sigma\),
and compatibility with both actions and conjugation. `M.FPoints D`
is the subtype fixed by descent. `compare` uses the determination of
the character and the comparison of realizations to produce an
isomorphism preserving the twist, under the duality, root system and
realization statements. Such isomorphisms commute with descent and
preserve rationality.

`M.Conorm D q p` says that \(q\) has a toral representative whose
image in the marked quotient torus gives the rational point \(p\).
`M.Norm` composes this relation with a special prenorm. For a special
point in the original torus, `conorm_exists` deduces unique existence
from `EndoscopicPairStatement` and connected reductivity of the
original group. Injectivity of the marking reduces rationality to
the twisted torus criterion and uniqueness to `represents_unique`.
