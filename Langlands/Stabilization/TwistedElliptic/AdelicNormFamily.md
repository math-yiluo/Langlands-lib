# A common source for open adelic norm maps

Let $E/F$ be a finite Galois extension of number fields. For an affine
commutative group $T$ over $F$ with $T_E$ a split torus, an isomorphism
$c:U\simeq T_E$ gives a homomorphism

$$
(\operatorname{Res}_{E/F}U)(\mathbb A_F)
\xrightarrow{\operatorname{Res} c}
(\operatorname{Res}_{E/F}T_E)(\mathbb A_F)
\xrightarrow{N} T(\mathbb A_F).
$$

`Adelic.normFamily` is this composite. The common source allows comparison
of two such maps for different $T$ and $c$, as in the norm pair criterion
of `AdelicNormEdge` for the comparison in Labesse IV.2.1. The construction
and its openness follow from the geometry of the norm in the Library.

`norm_geometry` uses `GaloisNorm.baseChange_geometry`. Over $E$ the norm
has a scheme section, and the connected source maps onto the kernel by
removing the section component. This gives surjectivity and geometric
connectedness. Both properties descend along the surjective projection
from the base change of the target to the target over $F$.

`normFamily_continuous_open` combines those two properties with smoothness
from `galoisNormSmoothness`. Restriction takes $c$ and its inverse to
mutually inverse maps, so precomposition with the first preserves all three
properties. The affine point topology gives continuity, and
`Global.isOpenMap_adelic_postcomp` gives openness. This argument uses
surjectivity of a scheme morphism and makes no assertion of surjectivity
on adelic points.
