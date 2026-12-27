# Lifted conjugation on the geometric adeles

`liftedConjugation` proves `LiftedConjugationStatement`. The connected
case realizes the conjugation action in the crossed module of Labesse,
*Stable twisted trace formula: elliptic terms* (2004), §§I.1–I.2, pp. 478–479.
The two enlargement cases concern the diagram of covers and the central
enlargement in §§IV.1–IV.2, pp. 509 and 513–514.

## Descent and the connected case

For a closed inclusion $a:A\to H$ and a simply connected derived cover
$C\xrightarrow{\pi}D\xrightarrow{d} A$, put $\rho=a\circ d\circ\pi$.
`descentOfCover` verifies `LiftedConjugation.Descent` for every subgroup
functor centralizing $a(A)$. Indeed $C$ is semisimple, and the two closed
inclusions after $\pi$ leave its central kernel unchanged.

`connectedLift` uses `reductiveCentralDerivedProduct` to choose a central
torus of $A$ whose product with its derived group is epimorphic. By
`CoverPreimage.isCentralFppfCover_centralProduct` this multiplication
is an fppf cover. Pull back along the given test point, identify the
derived coordinate in the chosen $D$ by equality of subgroup functors,
and pull back once more along $\pi$. On this composite cover the point
is central times an image of $C$. The central coordinate maps into the
centralizer of $a(A)$, as required in `connectedAction`.

By `Descent.isAction`, conjugation by these lifts gives a unique output.
Projected conjugations agree, so the central kernel and fppf perfectness
make them agree on $C$ itself. The conjugate therefore descends. One lift
computes products, products of lifts on a common refinement compute
composition, and actual cover points give inner conjugations. Pullback by
the map of the test scheme induced by a Galois element preserves the graph.

## The two enlargement cases

For the ambient action, `localProduct` first pulls back the given fppf
multiplication $Z\times G\to H$. `centralizer_le` shows that a point
centralizing $G$ commutes with any point of $H$ after this pullback, hence
on the original scheme. Thus the central coordinate obtained by applying
`connectedLift` to the $G$ factor maps into the center of $H$. Combining
it with the first factor gives the local lift required by `ambientAction`.

For the stable action, write $a:A\to H$ for the enlarged subgroup.
For a point in $a(A)$ the $G$ coordinate of the local product is in $I$,
since $Z$ lies in $a(A)$ and $j^{-1}(a(A))=I$. This gives `stableFactor`,
a central factorization of $A$ through $I$. `CentralFactor.derivedCover`
applied to the open immersion $I^\circ\to I$ identifies the given
simply connected derived cover of $I^\circ$ as a derived cover of $A$
with the composite inclusion. The commuting square for $\ell$ identifies
its projection to $H$ with the one in the statement. The result now
follows from `connectedAction` for $a$.
