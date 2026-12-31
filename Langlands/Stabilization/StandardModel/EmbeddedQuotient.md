# The barred centralizer of a lifted parameter

`Langlands.Stabilization.StandardModel.EmbeddedQuotientStatement` identifies the centre and component factors in the orbit calculation of Arthur, *The Endoscopic Classification of Representations*, §4.4, pp. 194–196, (4.4.5)–(4.4.8), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §5.6, pp. 126–127, (5.6.17)–(5.6.23). It is a derived matrix group statement.

Suppose the ambient dual group is algebraic and the parameter lands in a standard datum $D$. Write $S'$ for the centralizer of the lifted parameter in the endoscopic dual group and $Z'$ for the fixed endoscopic centre. Let $B$ be a barred realization of the ambient parameter centralizer and $Q$ a barred quotient of the image of $S'$ by the image of $Z'$ in $B$.

`EmbeddedQuotient.project` maps $S'$ onto its image in $B$. `EmbeddedQuotient.Comparison` says that composing this map with the projection of $Q$ gives a regular central quotient with kernel $Z'$ and maps the identity component onto the identity component. It also identifies the order of the kernel of the **second** projection with `barredCentreOrder D`, the index in $Z'$ of its intersection with the fixed ambient centre.

`Comparison.barred` therefore realizes the barred centralizer of the lift using the matrix group of $Q$ itself. `Comparison.component_order` equates its number of components with the cardinality of the lifted parameter's component group. The identities use natural cardinalities and indices, with value zero for infinite orders. The elliptic application supplies finiteness separately.
