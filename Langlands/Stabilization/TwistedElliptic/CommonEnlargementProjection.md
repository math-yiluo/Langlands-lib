# Projections of a common central torus quotient

`CommonEnlargement.exists_projections` constructs a common ambient group for two
`AdelicPair`s whose auxiliary tori meet the original group in the same twisted
centre. The two resolutions may refer to different subgroups of the original
group. This is a consequence of the quotient construction in
`CentralEnlargement` and the defining overlap equalities in `AdelicCosets`.

Write $G$ for the original group, $Z_L$ for the twisted centre, and $j_i,z_i$
for the closed embeddings of $G,Z_i$ into $H_i$. Choose a representative
$u:Z_L\to G$ by `exists_twistedCenter_torus`. For each $i$ the overlap
condition lets $j_i u$ factor through $z_i$. Invert this factor in the
commutative group $Z_i$ to obtain $e_i$ such that $z_i e_i=(j_i u)^{-1}$.
The factor is a closed immersion because its composite with $z_i$ is a
closed immersion, and inversion is an isomorphism. Thus the product map
$e=(e_1,e_2)$ is also a closed immersion.

Use `normalSubgroupQuotient` to divide $G\times Z_1\times Z_2$ by the
central graph $(u,e)$. This gives a `CentralTorusQuotient` $X$. Multiplication
of the commuting images of $G$ and $Z_i$ in $H_i$ induces a homomorphism
from the product, using projection on the $i$th torus. It kills the graph by
the formula for $e_i$. `FpqcHomDescent` therefore gives a homomorphism
$X.H\to H_i$. Its restrictions to the original group and auxiliary torus
follow by applying the two product inclusions. `Projection` records these
identities, a section of the torus projection and a closed embedding of its
torus kernel. The kernel computation is on all test schemes, by projecting
a point to each factor.

## Keeping the quotient fixed

`CommonEnlargement.pair` performs the construction of
`AdelicPair.nonempty_of_generation` in `AdelicEnlargementReductionProof`
with a specified $X$. It assumes the overlap and closed-subgroup generation
conditions for the subgroup $I$ in the resolution. The derived cover in the
resolution gives reductivity of $I^\circ$. The image of $I^\circ\times X.Z$
in $X.H$ pulls back to $I$ along $X.j$ by generation and the inverse image
calculation `CentralTorusQuotient.comap_j_eq`. Choose compatible maximal
tori by `exists_maximalTorus_identityComponent_le`, then take their images
with $X.Z$ as in `CentralEnlargement`. The map to the resolution quotient
descends using `kernel_torusImageπ_comp` and `torusV`. Its kernel is the
smaller torus image by `range_kernel_torusV`. The resulting pair has ambient
group, torus and embeddings given directly by $X.H,X.Z,X.j,X.z$.
