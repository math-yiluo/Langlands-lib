# Separating characters at finitely many places

`IsSeparatingOn F Allowed` means that evaluation on `Allowed` gives a linearly independent
family for every finite subset of the set `F` of complex linear functionals.

`sum_filter_eq_of_identity` groups the terms of a weighted sum by their functionals. Each
coefficient in the grouped sum is the weight of a fibre, with the prescribed coefficient
subtracted at the distinguished functional. The identity on `Allowed` makes every grouped
coefficient vanish, so the distinguished fibre has the prescribed weight.

`sum_filter_eq_of_product_identity` keeps the vectors at all but one place fixed and uses
`Function.update` to vary the vector at that place. The one-place result restricts the
identity to the distinguished fibre there. Induction on the finite set of places then
shows that the joint fibre has the prescribed weight. In particular, a nonzero prescribed
weight implies that some index has the distinguished functional at every place.

The argument is linear algebra applied to the separation of the finite components in a
trace comparison. The local independence needed in that application is
`Langlands.Representation.Character.finiteFamilyLinearIndependence`, supplemented by a
restriction argument when the tests must have regular support.
