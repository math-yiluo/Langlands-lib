# Cartan decomposition and the SL₂ cutoff

This gives an entrywise form of the Cartan truncation in `SLTwoTruncation`
for an ultrametric normed field $F$. Set $K=\mathrm{SL}_2(\mathcal O_F)$,
where $\mathcal O_F$ is the closed unit ball. Write $r(x)$ for
`cartanRadius`, the maximum of the four entry norms of $x$.

Right multiplication by $K$ preserves both row norms by `rowNorm_mul`.
The adjugate formula gives $r(x^{-1})=r(x)$, so left multiplication by
$K$ preserves $r$ as well. For `cartan`, first rotate rows and columns
by determinant-one signed permutations so that the upper left entry $a$
has norm $r(x)$. The determinant condition forces $a\ne 0$. If the other
entries in its row and column are $b,c$, the lower unipotent with entry
$-c/a$ on the left and the upper unipotent with entry $-b/a$ on the right
clear both. These matrices belong to $K$ by maximality of the pivot.
Inverting the row and column operations gives $x=k_1 m k_2$ with $m$
diagonal and $k_1,k_2\in K$.

For a diagonal matrix $m=\operatorname{diag}(a,a^{-1})$,
$r(m)=\exp(|\log\|a\||)$. Together with `mem_truncationSet_iff` this proves
`mem_truncationSet_iff_radius` and `mem_truncationSet_iff_entries`.
The truncation at $T$ is precisely the set where every entry has norm at
most $\exp(|T|)$. At zero this is $K$.

The cutoff set is closed as the preimage of a closed ball in the entrywise
maximum norm. It is open as a finite intersection of inverse images of
positive-radius closed balls in $F$, which are open by ultrametricity.
Continuity of $r$ bounds it on compact sets, giving
`eventually_subset_truncationSet` as $T$ tends to positive infinity.
For a nontrivially normed locally compact $F$, properness of the finite
product and the closed embedding of the determinant-one locus also prove
compactness of each truncation set and of $K$.
