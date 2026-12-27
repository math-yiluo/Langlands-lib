# Transport of the marked Cartan

In the comparison of automorphisms in Kottwitz–Shelstad, §2.1, p. 19,
and §7.4, pp. 114–115, one can work with an isomorphism of geometric tori
once the dual groups are in matrix coordinates. This module derives the
required change of marking from two `MatrixPairing` models over the same
twisted matrix group. It does not require that their cocycles agree.

Let $j$ and $j'$ be the marked embeddings of the complex dual tori.
For an isomorphism $e$ from the first geometric torus to the second,
`Aligns` means

\[
   x j(e^*z) x^{-1}=j'(z)
\]

for every point $z$ of the second dual torus. Here $e^*$ is precomposition
by the cocharacter map of $e$. `aligns_iff` writes this using $(e^{-1})^*$.
`aligns_iff_range` shows that such an $e$ exists precisely when $x$
conjugates the first image onto the second. In the reverse direction
`exists_latticeEquiv_of_conj` uses the weight descriptions in the two dual
models to recover an isomorphism of cocharacter lattices. The geometric
tori are split, so `exists_iso_of_cocharacterEquiv` realizes this map.

The marked torus is maximal in its dual group. Indeed, a basis of the
cocharacter lattice puts the weight description into the form defining a
matrix torus. The dual model says that the centralizer inside the dual
group is exactly this torus. This proves `maximal` and the same argument
applies to a conjugate of the marking. Given $x$ conjugating the two dual
groups, `adjust` uses `matrixMaximalTorusConjugacy` in the connected
algebraic target dual group to find $y$ there such that $yx$ carries the
markings. The result includes the geometric torus isomorphism.

For a single pairing this proves the first clause of `Cartan`. For the
second, `matrixTorusFixingInner` applies to the algebraic, connected,
reductive dual group and its connected diagonalizable self-centralizing
torus. It realizes conjugation by a normalizer element fixing the torus
pointwise as conjugation by an element of the torus. Thus `cartan`
provides both hypotheses used in `MarkedNormalizer`. Preservation of the
endoscopic character is a separate issue.
