# Natural coordinates on a dynamic unipotent subgroup

Let $G$ be a smooth affine group scheme over a field $k$, and let
$\chi$ be a cocharacter. `radicalPoints χ A` is the subgroup of
$G(A)$ determined by `Dynamic.unipotent χ`. The coordinates in this
module are an internal construction for change of variables on these
subgroups, including for adelic coefficient rings.

`RadicalCoordinates χ` chooses a finite family of free homogeneous
polynomial generators of positive degrees on the cyclic weight cut
associated to conjugation by $\chi$. The index character is the
identity character of $\mathbb G_m$. Existence (`nonempty`) follows
from `exists_aeval_bijective_cyclicTail` applied to the formally smooth
finite type coordinate algebra of the affine group.

`cut` restricts the ambient model equivalence to the subgroup via
`mem_unipotent_iff_modelPoint`. Evaluation on the free generators is
bijective by `coord_eq_of_apply_eq` and `exists_coord_eq`. Their
composition `chart` gives the coordinates on the actual subgroup.
`chart_natural` and `symm_natural` show that both directions respect
extension of the coefficient algebra, using naturality of the model
and of coordinate evaluation.

For a topological coefficient ring, `homeomorph` uses the topology
induced from the affine point space of $G$. The forward coordinates
are continuous because each generator lifts to an ambient regular
function. In the inverse direction every ambient coordinate restricts
to a polynomial in the given generators. Its evaluation is continuous,
which suffices by `continuous_modelPointEquiv_symm`.
