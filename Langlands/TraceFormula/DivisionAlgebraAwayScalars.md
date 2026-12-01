# Scalar ideles under the common away isomorphism

Let `A` be a finite-dimensional algebra over a number field `F`, with unit group scheme
`D = FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`, and let `G` be `GL_n` over `F`.
A structure `DivisionAlgebraAwayCharts A n p₁ p₂` supplies matrix charts of `A` at every place
other than the finite places `p₁`, `p₂`, and `awayHomeomorph` is the resulting isomorphism of
the adelic subgroups with trivial coordinates at `p₁` and `p₂`.

## Local coordinates

`affinePointsEquiv_atPlace` and `localGLEquiv_atPlace` express the local unit and the local
matrix of an adelic point as the image of its adelic unit or matrix under the coordinate
projection `adeleProjection F j`. Both are instances of naturality of the point comparisons
(`FiniteAlgebraUnits.affinePointsEquiv_naturality`,
`GroupScheme.GeneralLinear.affinePointsEquiv_naturality`).

`localGLEquiv_awayHomeomorph_finite` and `localGLEquiv_awayHomeomorph_infinite` give the local
matrix of `awayHomeomorph x`: at a finite place it is the image of the local unit of `x` under
the chosen chart, and at an archimedean place under the specialization
`infiniteCompletionMatrixChart` of the infinite chart.

## Scalars

`divisionAdelicScalar F A t` is the point of `D` attached to a scalar idele `t`. Its local unit
at a place is the scalar given by the local coordinate of `t`
(`affinePointsEquiv_atPlace_divisionAdelicScalar`). A chart is an algebra isomorphism over the
completion, so it sends this scalar to the scalar matrix (`units_mapEquiv_algebraMap`).

For an idele `t` whose coordinates at `p₁` and `p₂` are `1`, the scalar point lies in the away
group (`divisionAdelicScalar_mem_away`), and so does the scalar matrix (`scalar_mem_away`).
`adelicHomeomorph_awayHomeomorph_scalar` proves that `awayHomeomorph` sends the scalar point of
`t` to the scalar matrix of `t`. The proof compares the two adelic points place by place with
`AdelicGroupPoints.ext_atPlace`: at `p₁` and `p₂` both coordinates are trivial, and elsewhere the
local chart formula applies.

## Canonical positive subgroups

Assume `A` is nontrivial and every nonzero element is a unit, and that `D` is connected
reductive. Then the canonical positive subgroup of `D` is the image of the positive real scalars
(`canonicalSubgroup_division_eq_positiveScalar`), and for `0 < n` the canonical positive subgroup
of `G` consists of the positive scalar matrices (`GeneralLinearGroupPoints.mem_splitCentre_iff`).
Positive real ideles have trivial finite coordinates, so both subgroups lie in the away groups
(`canonicalSubgroup_division_le_away`, `canonicalSubgroup_matrix_le_away`).
`awayHomeomorph_mem_canonicalSubgroup_iff` states that an away point of `D` lies in the canonical
positive subgroup exactly when its image lies in the canonical positive subgroup of `G`.
