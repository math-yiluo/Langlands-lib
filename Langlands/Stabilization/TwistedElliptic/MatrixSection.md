# Weil sections and the endoscopic extension

Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §7.1, pp. 105–106,
(7.1.1), take an $L$-embedding $\eta$ and an element $s$. The inverse
construction in Lemma 7.2.A, p. 108, generates an extension from the
connected twisted centralizer and the image of the Weil group.
`MatrixSection` isolates this step in the matrix convention of
`Endoscopy.Data.EndoscopicDatum` (compare §2.1, pp. 17–18).

Write $S$ for the matrix of $s\widehat\theta$, $c(w)$ for the first
coordinate of $\eta(w)$ and $a'$ for the cocycle in the commutation
relation. The input includes semisimplicity of $S$, a continuous
homomorphic lift $(c(w),w)$ and the equation
$$ S c(w)=a'(w)c(w) S. $$
Here $a'$ is cohomologous to the specified $b$. This formulation works
for each fixed global class separately. `MatrixClasses` describes the
passage to prescribed local classes. The torus embedding and the choice
of the cohomological parameter are separate from this construction.

Let $C$ be the centralizer of $S$ in the dual group and $H=C^\circ$.
Conjugation by $c(w)$ preserves the dual group since it is the kernel of
projection to the Weil group. The equation and centrality of $a'(w)$
then show that conjugation preserves $C$. Continuity and preservation of
$1$ imply that it preserves $H$. Thus
$$ \mathcal H=\{(g,w):g c(w)^{-1}\in H\} $$
is a subgroup, with kernel $H$ and the indicated section. The equation
extends from the section to all of $\mathcal H$ by commuting $S$ and
$a'(w)$ with $g c(w)^{-1}$. Assuming the dual group closed, $C$ and
its identity component are closed. Taking the inverse image under
$(g,w)\mapsto g c(w)^{-1}$ proves the required relative closedness.
This gives `MatrixSection.datum`.

Conversely, `ofSplitting` restricts the datum's commutation relation
to any continuous splitting. The prescribed kernel and multiplication
by the section identify the recovered subgroup with the original
subgroup (`extension_ofSplitting`). The twisted element and cocycle
are unchanged, giving `datum_ofDatum` for the chosen splitting.
