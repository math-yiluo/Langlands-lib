# Common refinement of connected enlargements

`commonEnlargement` proves `CommonEnlargementStatement` in
`EnlargementIndependenceReduction`. The proof combines the product quotient
in `CommonEnlargementProjection` with the stable centralizer results in
`AdelicEnlargementReductionProof` and `StableModelGenerationProof`.

## Inverse images under a projection

Let $Q$ project to $P$ by a homomorphism $\pi$ which agrees with the two
embeddings of $G$ and induces a split projection $f$ on auxiliary tori.
Multiplication $P.Z\times G\to P.H$ factors through $\pi$ by the section
of $f$. Surjectivity of multiplication implies surjectivity of $\pi$.
The homomorphism is flat by `GroupScheme.flat_of_surjective` and locally
of finite presentation by finite type over the field and local Noetherianity.

Suppose closed subgroups in $P.H$ and $Q.H$ contain the respective auxiliary
tori and have equal inverse images in $G$. For a test point $x$ in $Q.H$,
`AdelicPair.local_product` writes it fppf locally as a torus point times
a point from $G$. On this cover the torus point drops out of both
membership tests, so $x$ belongs to the second subgroup precisely when
$\pi x$ belongs to the first. Membership descends along the cover by
`SubgroupFunctor.mem_range_of_comp_mem_range`.

Apply this first to the two auxiliary tori, using equality of the overlaps.
The kernel of $\pi$ is then inside $Q.Z$, where it is the kernel of $f$
by injectivity of the torus embedding into $P.H$. This proves
`CommonEnlargement.ambient`, including closedness and centrality of the
kernel. For two pairs over the same subgroup apply the same inverse image
argument to $P.A$ and $Q.A$, using their restriction equalities.

## Restriction and construction

The latter inverse image equality gives both the restriction
$\alpha:Q.A\to P.A$ and a factorization of the torus kernel in $Q.A$.
Pull back $\pi$ along $P.a$. The projection of the pullback onto $P.A$ is
surjective and factors through $\alpha$, proving its surjectivity. The
same flatness and finite presentation argument applies here. Cancelling the
subgroup embeddings identifies the kernel, and centrality and closedness pass
to the factor through $Q.a$. This supplies the two central sequences in a
`Refinement`.

For the rational stable centralizer `center_inf_stable` identifies both
overlaps with the twisted centre. Take the common quotient from
`CommonEnlargement.exists_projections` and form a pair for the first
resolution using `CommonEnlargement.pair`. The generation condition follows
from `range_stableι_le` and `range_identityComponent_full_le`. Restricting
each of the two projections as above gives the required refinements.
