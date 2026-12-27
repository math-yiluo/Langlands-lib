# The orthogonal vector representation in a mixed tensor

`OrthogonalStandardStatement` gives the second-factor simplicity criterion used with the ordinary part of `ParameterFibreStatement`. Its motivation is James Arthur, *The Endoscopic Classification of Representations*, §4.6, pp. 213–214, where the standard tensor of a symplectic and an orthogonal factor at distinct indices is irreducible. This is an internal linear algebra lemma for that assertion. The group image conditions are explicit hypotheses.

Let $B:G\to\mathrm{GL}(\mathbb C^I)$ be a representation on a finite coordinate set. Let $Q$ be any invertible symmetric complex matrix. Suppose $B(G)$ contains every $D$ with $D^tQD=Q$ and $\det D=1$. When $|I|=2$, suppose it also contains some isometry of determinant $-1$. Then a complex subspace invariant under every $B(g)$ is zero or the whole space.

The dimension-two qualification matters. For the form $2xy$, diagonal matrices $\operatorname{diag}(a,a^{-1})$ give the full special orthogonal group and preserve each coordinate line. The extra isometry exchanges the two lines. The formulation allows the image of the full L-group to supply this element even if the connected dual group only gives the determinant-one matrices.
