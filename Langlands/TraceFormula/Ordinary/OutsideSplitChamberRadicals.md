# The split SL₂ coefficient from ordered determinants

For a unitary Hecke character over a number field, unramified outside the
chosen set, `SplitDual.determinant_normalizing` identifies the coefficient
constructed from the ordered adjoint determinants with
`SplitDual.normalizingCoefficient` for every Levi space of the rank-one
model. The order in Arthur, *A stable trace formula I. General expansions*,
§3, pp. 42–43, pairs a chamber with its opposite. The two subgroups in
the intersection are therefore both the opposite radical.

In the three-dimensional matrix model each unitriangular subgroup is closed.
An off-diagonal entry recovers twice the parameter. The subgroup is the
equalizer of the matrix projection and the polynomial matrix reconstructed
from that entry. `upper_closed` and `lower_closed` use this description.

When the coroot is active, exactly one signed index contributes. The
positive chamber selects the lower radical, and the other chamber selects
the upper radical by double inversion of the character. `lie_lowerRadical`
and `lie_upperRadical` identify their Lie spaces. When the coroot is
inactive the index set is empty and the radical is trivial, with zero Lie
space since every curve in it is constant. These calculations give
`axisRadicals` with both required Lie decompositions.

The coroot twist, finite order from the Hecke character, star compatibility
and unitarity now give `Satake.determinantCoefficient_eq` in this model.
`distinct_normalizing` converts the result to the original root coordinates,
including at singular base parameters. The calculation concerns the outside
coefficient of the torus term.
