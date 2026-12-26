# Full centralizers of charted tori

`MatrixSubtorusCentralizerStatement` is conditional on `MatrixSchemeStatement`.
For a connected reductive matrix group $H$ and a subgroup $T$ with a torus
chart, put $C=H\cap Z_{\mathrm{GL}_n(\mathbb C)}(T)$. The conclusion
`neutral C = C` asserts connectedness in the classical topology of the full
matrix centralizer. If $T$ is maximal among charted tori in $H$, the second
conclusion is $C=T$.

This is the matrix consequence of the structure theorems for torus
centralizers and `GroupScheme.MaximalTorusCentralizerStatement` under the
given realization hypothesis. Passing from scheme connectedness to the
classical topology is part of this comparison. For a subtorus with a torus
as its connected centralizer, the first equality excludes any further
components. Both conclusions concern the ambient connected group $H$.
