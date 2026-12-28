# Geometric marking before the choice of a dual point

`MarkedFrameStatement` is an internal geometric step toward `MarkedIndexStatement`
in the comparison of marked tori of Labesse IV.3.2. The starting point is an
elliptic endoscopic pair $A$ with a realization $H$ and an elliptic maximal
$F$-torus $i:U\to H$ as in `EllipticEndoscopy.EllipticTorus`. Write $J=A.I$.

For two endoscopic tori $T,S$ of a fixed quasi-split chart,
`MarkedIndex.Frame T S` consists of isomorphisms $t$ of the full tori and
$e$ of the coinvariant tori over the algebraic closure. The map $t$
intertwines the twists and induces $e$ via the quotient maps. On the full
tori the assignment $(\alpha,v)\mapsto(\alpha\circ t^{-1},t\circ v)$
identifies the absolute root and coroot pairs in the ambient group.

Assuming `EndoscopicPairStatement`, the geometric assertion asks for an
endoscopic torus $T$ and a frame from $T$ to $J.T$. The point map $w$ of $e$
must be induced by an ambient conjugation respecting the twists, in the sense
of `EndoscopicTorus.Carries`. There must be an $F$-isomorphism $f$ from the
coinvariant torus of $T$ to $U$. On geometric points, $i\circ f$ agrees with
the original marking composed with $w$ and conjugated by a single element
of $H(\bar F)$. The root and coroot pairs of $H$ for these two markings
must correspond via $e$.

`MarkedFrameReductionStatement` asserts that this suffices for
`MarkedIndexStatement`. The motivation is that the absolute pairs identify
the coroot lattices and the intertwining of twists identifies their fixed
parts. This suggests transporting the original dual point along this
identification. The statement of the reduction retains both hypotheses of
`MarkedIndexStatement`, including `EndoscopicTransportStatement` for the
lift in the pre-endoscopic complexes.

In particular, the elliptic clause of `EndoscopicPairStatement` allows a
representative $r$ with `D.Identifies X.point r y` in the image of the
elliptic torus. The part relevant to constructing a good index from a frame
is the assertion that every endoscopic torus is geometric.
