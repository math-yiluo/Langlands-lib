# Central equivariance of mixed derivatives

The mixed invariant derivatives in `Ordinary.Archimedean` implement the
two-sided differential operators in the Schwartz conditions of Knapp,
*Representation Theory of Semisimple Groups*, p. 450. For the central law
of Arthur, *A stable trace formula I*, §1, pp. 13–14 of the retained PDF,
the derivatives themselves obey that law.

Indeed, if $f(zx)=\zeta(z)^{-1}f(x)$, differentiate the identity at
$x\exp(tX)$ in $t$ at zero. This proves `IsEquivariant.left`.
For `IsEquivariant.right`, move $z$ past $\exp(tX)$ by centrality before
differentiating. Induction over the two lists of Lie algebra elements gives
`IsEquivariant.mixed`. No differentiation of the character is involved.

On compactly supported tests modulo the center, `archCompactDerivative`
is continuous with values in $C(G,\mathbb C)$ with its compact-open topology.
On each support piece this follows from the term for the given derivative
in the infimum defining the smooth topology. The locally convex final
topology gives continuity on the full space. With both lists empty, compose
with point evaluation and then with the continuous Hecke inclusion.
The evaluations separate functions, so the compact and Hecke spaces are
Hausdorff.
