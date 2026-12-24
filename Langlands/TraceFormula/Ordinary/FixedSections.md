# Fixed vectors in a section model of induction

The restriction to unramified inducing representations after (3.14) in
Arthur, *A Stable Trace Formula I*, §3, pp. 47–48, motivates this criterion.
It concerns a section model for $i:M\to H$, with compact level given by
$l:K\to H$ and inducing level by $j:U\to M$.

`CompactPicture` imposes two conditions. The $K$-orbit maps of vectors in
the dense section submodule are locally constant. A section is determined
by its values at points $x$ such that for each $u\in U$ one has
$i(j(u))x=xl(k)$ for some $k\in K$.

`compactPicture_of_factorization` proves the second condition when
$i(j(U))\subseteq l(K)$, every element of $H$ is a product $px$ with $p$
in a subgroup $P$ and $x$ in the normalizer of $l(K)$, and evaluation at
$px$ is a linear transformation of evaluation at $x$ depending only on $p$.
Conjugation by $x^{-1}$ gives the required element of $l(K)$. In the adelic
application this leaves the factorization away from the test places and
parabolic covariance to verify for the chosen realization.

For compact $K$, `inducing_fixed` shows that a nonzero $K$-fixed vector in
the Hilbert space implies a nonzero $U$-fixed vector in the inducing space.
The distinction between the dense sections and the completed space matters
because point evaluation is only given on sections. `fixed_section` uses
density to find a section pairing nontrivially with the fixed vector. Its
orbit is finite by compactness and local constancy. Summing once over each
point of that orbit gives a fixed section by permutation of the summands
(`orbit_sum`). Unitarity makes its pairing the original pairing times the
positive orbit size. Finally a nonzero value at a determining point is
$U$-fixed by the transformation and translation laws for sections.
