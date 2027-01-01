# Local slices for common projections of special enlargements

`specialProjectionLocalSlices` proves `SpecialProjectionLocalSlicesStatement`.
It chooses matched matrix representations for each of the two inner forms
by `innerMatched`. These choices work simultaneously at every place.

Fix a place and representatives of the two related points. The first
representative is admissible by the defining condition on the special point.
Thus `hasTangentModel` supplies a smooth local model of the first stabilizer,
an identification with its subgroup supported at the chosen place, and
the tangent comparison over a further field. For the two rational reference
subgroups the corresponding identifications come from `atOnly_image`.

`inner_restriction` uses the relation of the points to restrict the inner
projection to their stabilizers at this place. `stable_restriction` gives
the projection on the stable side, with evaluation maps into the two
algebraic subgroups. These projections have the same kernel parameters.
Applying `charts_over` to the identifications and the tangent comparison
gives the five compatible charts. The two cases of the place use the
respective complete normed field structures given by `chartNorm` and
`chartField_at`.

To obtain `ProjectionCharts`, evaluate the inner lift at the place and
take the stable section in the source algebraic subgroup. Evaluation
preserves products, and the commuting squares `incl_eq` and `proj_eq`
give the required four parameter identities. The chart derivatives
and change of basis are unchanged. Finally `ProjectionCharts.slices`
converts the charts into the required slices, including the density
identity from the common kernel and the reference chart.
