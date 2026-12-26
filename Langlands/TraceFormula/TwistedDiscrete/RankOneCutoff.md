# Disjointness of high minimal cutoffs in relative rank one

Suppose the simple relative roots form the singleton $\{\alpha\}$. For the minimal parabolic $P$ and an adelic point $x$, `HasDisjointMinimalCutoff` means that at most one coset in $P(F)\backslash G(F)$ has nonzero chamber cutoff at its translate of $x$. This is required at every $x$.

`exists_disjointMinimalCutoff` derives this property for all sufficiently regular parameters $T$ from `iwasawaSiegelCovering` and `iwasawaSiegelReduction`. Write $W$ for the full weight of $\alpha$ and take the positive vector $v$ from the fixed generic cocharacter. If $W(Y)>0$ but $\alpha(Y)\leq 0$, then $W(Y)v-W(v)Y$ is strictly dominant while its weight vanishes, contradicting `fullWeight_pos_of_simple_pos`. Thus any contributing translate lies above the cutoff also in the simple root coordinate.

Move two such translates by elements of $P(F)$ to the minimal Siegel set. The chamber condition is unchanged. Once $\alpha(T)$ exceeds the Siegel lower bound, both points lie in the full Siegel set. Reduction forces the rational element relating them into $P(F)$, and undoing the two moves gives equality of the original cosets.

For a left rational invariant function $f$, `sub_truncation_eq_tsum` expands $f-\Lambda^T f$ as the sum of the translates of its minimal constant term times the cutoff. Indeed the defining alternating sum has only the empty and full root subsets, and the full term evaluates to $f$. Under disjointness, `HasDisjointMinimalCutoff.tail_product` writes the product of the conjugate of one such difference with another as one coset sum of products. Both sums are supported on the same singleton or are zero. This pointwise argument needs no integrability assumption.
