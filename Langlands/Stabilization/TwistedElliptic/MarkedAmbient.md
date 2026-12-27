# Recovering an ambient transporter from a marked matrix equivalence

`MatrixPairing.related_of_markings` recovers the pre-index relation on
geometric points from `SectionMatch` at a torus isomorphism $e$. This is a
step in comparing Kottwitz–Shelstad, *Foundations of Twisted Endoscopy*,
§§7.1–7.2, with the geometric equivalence in Labesse, *Stable twisted
elliptic terms in the trace formula*, §IV.3, pp. 517–518. The formulation
with two matrix realizations is internal to the comparison.

## Hypotheses

Write $j$ for `fullMark`, the embedding of the full ambient dual torus.
Write $m$ for `mark`, the embedding of the dual of the coinvariant torus.
`AmbientMarking` requires three compatibilities at each end.

* For the quotient $N:T\to T_\theta$, one has $m=j\circ\widehat N$.
* The centralizer of the image of $m$ inside the ambient dual group is
  exactly the image of $j$.
* Conjugation by the twisted matrix on $j$ realizes pullback by the
  geometric twist.

The two ambient models must agree on the embedding of the second full
torus. The pre-index conclusion also uses equality of the Weil projections.
The theorem assumes these conditions. It does not assert existence of
such realizations or identify the attached characters.

## Proof

Take an equivalence $x$ aligned at $e$. Conjugation carries centralizers
to centralizers, so $x$ carries the full dual torus onto its counterpart.
Diagonalizing the two torus embeddings and using their weights gives an
isomorphism of cocharacter lattices. Split torus duality realizes this
isomorphism by a geometric torus isomorphism $f$ with
$$x j(\widehat f(z))x^{-1}=j'(z).$$
The comparison property of the first ambient model, applied with $x^{-1}$,
then realizes $f$ by an ambient geometric conjugation.

The central factor in the twisted matrix relation commutes with the
second full torus. Consequently $f$ intertwines the two twists. Alignment
and the description of $m$ also imply $N'f=eN$. In both arguments the
proof checks the square on dual points, cancels the injective embedding,
and uses separation by characters and determination of split torus maps
by cocharacters. Passing to geometric points gives `ambient_carries`.
`MarkedGalois` supplies the remaining root and Galois conditions.
