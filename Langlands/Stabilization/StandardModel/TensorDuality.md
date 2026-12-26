# Duality of the rectangular and square matrix representations

`TensorDualityStatement` gives a matrix calculation underlying the duality involution on summands of the adjoint representation. See Arthur, *The Endoscopic Classification of Representations*, §4.6, pp. 213–215, especially the classification of self-dual standard representations on p. 214 and Lemma 4.6.1 (4.6.2). See also Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §5.8, pp. 140–142, especially the discussion of types on p. 141 and Lemma 5.8.1 (5.8.9). The result here is a derived linear algebra input. It treats tensor factors with given pairings. The index sets of summands, the exchange of blocks for the unitary group and the irreducibility assertions require additional arguments.

For finite coordinate sets $I,J$ write $M_{I,J}$ for the complex matrices of that shape. In tensor coordinates a rank one tensor is $x y^t$. For square matrices $P,Q$ on $I,J$ respectively, define the bilinear form `pair` by
\[
 b_{P,Q}(X,Y)=\operatorname{tr}\big(X^t P Y Q^t\big).
\]
On $xy^t,zw^t$ this contracts the two pairs of factors by $x^tPz$ and $y^tQw$. Transposition is ordinary, with no complex conjugation. For matrices $A,C$ on $I$ and $B,D$ on $J$, the pullback under the actions on the two arguments satisfies
\[
 b_{P,Q}(A X B^t,C Y D^t)=b_{A^tPC,B^tQD}(X,Y).
\]
Consequently forms identifying factors with duals produce a pairing of the tensor representations. Interchanging factors gives $b_{Q,P}(X^t,Y^t)=b_{P,Q}(X,Y)$. Exchanging arguments gives $b_{P,Q}(Y,X)=b_{P^t,Q^t}(X,Y)$. Scaling the two matrices by $c,d$ scales the pairing by $cd$. In particular if $P^t=\epsilon P$ and $Q^t=\epsilon' Q$, exchange has sign $\epsilon\epsilon'$, giving the product rule for orthogonal and symplectic types.

For invertible $P,Q$ this pairing has zero radical on both sides. For $I=J$ and $P=Q$ invertible, its restriction to `TensorBlocks.Signed I η` is also nondegenerate whenever $\eta^2=1$. These are the symmetric and alternating squares, both carrying symmetric pairings if the original form has either symmetry sign. The restriction assertion itself needs no symmetry hypothesis on $P$.
