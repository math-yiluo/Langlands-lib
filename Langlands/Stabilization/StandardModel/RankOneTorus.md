# The diagonal torus of a rank-one block

`RankOneBlock.chart` supplies the torus coordinates for the Weyl sum of
Arthur, *The Endoscopic Classification of Representations*, §4.1,
p. 167, (4.1.5), used in §4.5, pp. 207–209, (4.5.11)–(4.5.13),
and Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, arXiv:1206.0882v5, §5.7, pp. 134–135,
(5.7.12)–(5.7.15). The construction is internal to the matrix
presentation in `RankOne`.

Let $T$ be the image of $\operatorname{diag}(t,t^{-1})$. The four
readouts on this matrix are $t^e,t^{-e},0,0$. The first one determines
the matrix in the image by the reconstruction identity, since the
cleared denominator is nonzero there. Taking an $e$-th root over
$\mathbf C$ proves surjectivity of the first readout on $\mathbf C^\times$.
This gives the multiplicative equivalence `torusEquiv`.

To check algebraicity inside the ambient general linear group, use the
polynomial equations $AD=1$ and
$$
 A^m x_{ij}=P_{ij}(A,D,0,0),
$$
where $P_{ij}$ are `write` and $m$ is `power`. They hold on $T$.
Conversely, any matrix satisfying them has $A\ne0$. Taking $t^e=A$,
these same equations identify every entry of the matrix with the
corresponding entry of the image of the diagonal element. Finally,
$D^m P_{ij}(A,D,0,0)$ gives Laurent coordinates, and the inverse chart
reads the polynomial $A$. Maximality is a separate group calculation.
