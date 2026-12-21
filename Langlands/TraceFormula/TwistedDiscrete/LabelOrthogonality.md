# Orthogonality of the spectral selections

The pair in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206 consists of an infinitesimal character $\nu$ and spherical data $c^V$ away from the given set of places. In `NormalizedDiscrete.Label`, the function $c$ is stored on the whole adelic group. The selection only tests it on $D=G(\mathbb A^V)$, embedded by taking identity components at infinity and at the places in $V$.

`DistinctLabels` requires members with equal $\nu$ and equal restrictions $c|_D$ to be equal. `Label.zeroExtension` sets all values outside $D$ to zero, preserving the selected isotypic parts by `Label.parts_zeroExtension`. The image of any set of labels under this map satisfies `DistinctLabels`. Thus this condition allows the whole range of away characters while preventing duplication due to arbitrary extensions.

## Finite representatives

Let $K$ be compact and $K=D\cap U$ for some open subgroup $U$ of the ambient group. For $g\in D$, the image of $Kg$ in the discrete quotient by $U$ is compact, hence finite. Choose one $kg$ per image point. On $D$ equality modulo $U$ is equivalent to equality modulo $K$, so these choices give precisely one representative per coset $xK$ in $KgK$. This proves `exists_isDoubleCosetTransversal`.

For the outside level $K$, assume compactness and suppose each adelic point has components in the specified local open groups $L_p$ at almost every finite place. The subgroup `offSubgroup` imposing only the conditions at $p\notin V$ is then open by `isOpen_offSubgroup`. Its intersection with $D$ equals $K$, giving `outside_transversal`.

## Character uniqueness and orthogonality

Suppose an isotypic part belongs to both selections. By `isotypicPart_mem_selectedParts_iff` a single irreducible representative satisfies both sets of character conditions. Take its nonzero smooth $K$-fixed vector. Acting on it by the centre of the enveloping algebra identifies the two infinitesimal characters. At each $g\in D$, acting on the same vector by the sum over a finite transversal identifies both spherical values. In each case equality of the scalars follows from nonvanishing of the vector.

It follows that distinct labels in a family satisfying `DistinctLabels` have no common isotypic part. Distinct isotypic parts of an isometric Hilbert representation are orthogonal by `isotypicPart_isOrtho_of_ne`. Passing to sums and using the closedness of orthogonal complements proves `DistinctLabels.orthogonal` for the selected closed spans. This is a consequence of the selection predicates and applies to the main and the inducing representations alike.
