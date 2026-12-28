# Realizing a lattice of pairs of cocharacters

`FixedTate.realize_pairs` is a two-projection version of the lattice
construction used for `LatticeTorus.nonempty` in `PreTorusProof`. Its purpose
is to compare the Tate classes of two cocharacters using maps defined over
the ground field. It applies to any two anisotropic tori $U,V$ over a perfect
field $F$. Write $X(U)$ for the geometric cocharacter lattice of $U$.

For a Galois-stable submodule $Y\subset X(U)\times X(V)$, the proof constructs
an anisotropic torus $S$ and rational morphisms $p:S\to U$, $q:S\to V$.
The pairs of cocharacters obtained from $S$ by these maps are exactly $Y$.

The lattices of $U,V$ are free and finite since both tori split over the
algebraic closure. This gives freeness and finite generation for $Y$ over
$\mathbb Z$. Restrict the product Galois representation to $Y$. Its kernel
contains the intersection of two open subgroups fixing the two ambient
lattices, obtained from `torusLatticeGaloisContinuity`. Apply
`torusGaloisCocharacterRealization` with the first projection to obtain
$S,p$ and an equivariant additive isomorphism $e:Y\simeq X(S)$. The second
projection composed with $e^{-1}$ is also equivariant, so
`Endoscopy.Rigid.exists_hom_of_latticeMap` gives $q$. The two projection
formulas for $e$ prove the assertion about the image.

To check anisotropy, take a rational cocharacter of $S$ and base change it.
By `vanish_projection` each projection is zero, since the corresponding
rational cocharacter of $U$ or $V$ is trivial by anisotropy. Its preimage
under $e$ thus has both coordinates zero. Injectivity of base change on
cocharacters shows the original cocharacter is zero. The proof concludes by
`isAnisotropic_of_cocharacter_eq_zero`.
