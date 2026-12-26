# The two outer automorphism orders at a marked torus

The order of the image in Kottwitz–Shelstad (1999), §2.1, (2.1.8), is the
matrix factor `Nat.card U.Out`. The factor on the geometric side is the index
of the endoscopic Weyl group in the group of character-preserving
self-equivalences. Compare Labesse (2004), V.4, pp. 528–529. This module
derives equality of those two orders from a comparison of the actions on the
marked torus and its dual. The comparison uses the actual dual model of the
endoscopic group in [MatrixPairing](MatrixPairing.md).

## The inner subgroup

Write $S=T_\theta$ for the marked torus in $H$. `markedChoice` uses the
inclusion of this torus in the realization, together with a choice of simply
connected derived cover. For an automorphism $e$ of $S_{\bar F}$,
`weyl_iff_comparison` identifies membership of its point action in the
endoscopic Weyl group with conjugation on the torus as a group scheme.
In the forward direction the realization of the Weyl action gives a geometric
normalizer point. Its induced torus automorphism agrees on points with $e$,
so the two homomorphisms of split tori coincide. The converse evaluates the
conjugation identity on points.

Let $j$ be the resulting embedding of the dual torus. `Realizes e x` means
that conjugation by $x$ on $j(\widehat S)$ acts by precomposition with
$e_*$ on cocharacters. We pair $x$ with the **inverse** point action of $e$,
so that products correspond in the same order. By `DualModel.compare` and
closure of the Weyl group under inversion, this point action is Weyl exactly
when a matrix in $\widehat H$ realizes $e$.

`Cartan` asks for the two normalizer conditions of `HasDiagonalCartan` at
$j(\widehat S)$. A normalizer of $\widehat H$ can be multiplied on the left
by an element of $\widehat H$ to normalize the marked torus. A normalizer
centralizing the torus acts by an inner automorphism of $\widehat H$.
The dual model gives the remaining diagonalization and inclusion conditions.
For a datum automorphism $x$ realizing $e$, any $y\in\widehat H$ realizing
$e$ makes $y^{-1}x$ centralize the torus. This proves one direction of
`inner_iff`. For the other, an inner representative of the action of $x$
on $\widehat H$ already acts correctly on the torus.

## Comparison of actions

`Transports` requires that each character-preserving self-transport have a
paired matrix self-equivalence and that every matrix self-equivalence
normalizing the marked torus have a paired character-preserving transport.
This is a hypothesis about the two descriptions of self-equivalence. It does
not assert a choice of representatives compatible with multiplication.

`lifts` takes **all** pairs inducing dual actions. Composition of dual
pullbacks and inversion prove that these pairs form a subgroup of the product.
The first projection is onto since its image contains the generating
transports. By the first Cartan condition every matrix automorphism is in the
image of the second projection after multiplication by an inner one. Finally
`inner_iff` identifies the preimages of the two inner subgroups. These facts
construct `automorphismLifts`, so the index argument of
[TamagawaComparison](TamagawaComparison.md) gives `outerIndex_eq` under
`Cartan` and `Transports`.
