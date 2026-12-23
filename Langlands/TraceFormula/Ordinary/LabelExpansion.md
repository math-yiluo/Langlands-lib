# Spherical expansion of the projected discrete trace

For a central test level `T` and adelic levels `L`, `T.MatchesOutside L V`
identifies the image of the compact subgroup in the extension by the outside
unit with the subgroup used to define spherical labels. The canonical
projection onto the norm-one subgroup fixes each element of this image.
Thus `T.Unramified` and `UnitaryClass.OutsideFixed` give the same condition
on a representation. This argument uses the inclusion of subgroups and
requires no change of Haar measure.

Suppose the outside level algebra is commutative. For a compact lift whose
central projection is left invariant under this subgroup, every class in the
central support with nonzero character value belongs to a unique label fibre
at the given radius. Indeed, `character_zero_of_leftInvariantProjection`
forces an outside fixed vector, and `DiscreteData.label_iff_fixed` gives the
unique label. The label set is formed before central projection using the
isotypic parts in the main and proper terms.

`DiscreteComponent.projected_labels_of_invariant` applies `projected_labels`
with this coverage to obtain an absolutely convergent expansion under the
translate estimates on the lift. In particular this applies to the chosen
lift of the outside unit extension. The estimates pass to each label by
restriction of the selected space, so `labelTrace_congr` proves that the value
for each label agrees on any two estimated lifts with the same central
projection. `discreteAt_labels_lift` gives the expansion with either lift.

For a `DiscreteSystem.Level`, the matching of outside subgroups is part of
the level, and `sphericalOff` supplies commutativity from the hyperspecial
models. `Labels` tags each component label with its component index, and
`labelValue` evaluates its projected trace on the corresponding component
of the test. The theorem `discreteAt_labels` combines the component series
by absolute summation over the finite set of components. These deductions
use `OutsideFixed`, `HyperspecialLabels` and `HeckeSlices` and retain the
translate estimates as explicit hypotheses.
