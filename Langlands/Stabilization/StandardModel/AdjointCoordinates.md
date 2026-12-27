# The adjoint action in bases of standard summands

Arthur, *The Endoscopic Classification of Representations*, §4.6,
pp. 213–215, (4.6.1)–(4.6.2), decomposes the adjoint action using the
standard representation and the structure of the dual Lie algebra. Mok,
*Endoscopic classification of representations of quasi-split unitary
groups*, §5.8, pp. 141–142, uses the same method in Lemma 5.8.1.
`AdjointCoordinatesStatement` is a change-of-basis lemma for this step.
It assumes `FormAdjointStatement` and `UnitaryAdjointStatement` and
allows any finite basis index set $I$, including a disjoint union of
multiplicity, parameter and plane indices.

A `Frame n I` has a column matrix $C$ from the $I$ coordinates to the
ambient $n$ coordinates and an inverse row matrix. `Sends g C D A` means
$gC=DA$. It allows different source and target frames.

## Classical groups

Let $G$ preserve the form $J$ and contain its special isometries. Suppose
$J^t=-\eta J$ and $\eta^2=1$. The equivalence of the full matrix spaces

$$X\longmapsto (CXC^t)J$$

sends precisely the matrices satisfying $X^t=\eta X$ to curve tangents of
$G$ at one. If an isometry satisfies $gC=CA$, conjugation by $g$ acts in
these coordinates as $X\mapsto AXA^t$. The isometry may be in another
component.

## Unitary groups

For two frames $C,D$ the linear injection
$X\mapsto\operatorname{tensor}(CXD^t)$ has image the curve tangents of
the graph of the pinned involution $\theta$. Here `UnitaryAdjoint.tensor`
is the doubled Lie algebra coordinate map. Write $\rho(g)$ for the graph
element and $w$ for the swap of the two summands.

* If $gC=CA$ and $\theta(g)D=DB$, conjugation by $\rho(g)$ acts by
  $X\mapsto AXB^t$.
* If $gD=CA$ and $\theta(g)C=DB$, conjugation by $\rho(g)w$ acts by
  $X\mapsto A(sX^t)B^t$, with $s=$ `UnitaryAdjoint.sign n`.

The use of the exchanged source frames in the second formula permits the
two legs to have different bases. The result transports actions satisfying
the displayed matrix relations. It does not choose a basis for any
particular global parameter.
