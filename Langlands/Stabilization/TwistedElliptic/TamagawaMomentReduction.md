# Infinitely many finite places from the local character criterion

`auxiliarySphericalMoments_of_character_theory` proves
`AuxiliarySphericalMomentsReductionStatement`. The proof assumes finite type
for reductive corners and the absence of square-norm bounded characters for
normalized hyperspecial corners of nontrivial split simply connected groups.

Let $G$ be simply connected and non-quasi-split over the number field. It is
connected reductive and [has nontrivial points](TamagawaMomentPlaces.md).
Apply `IntegralIwasawaFamily.goodModelData` to the identity parabolic. This
gives a finite exceptional set $S$ and model data over the ring of $S$-integers.
Suppose the places with the required moments form a finite set. Applying
`exists_moment_place` outside its union with $S$ gives a completion with a
split maximal torus.

`isSimplyConnectedFieldExtension` and `hasNontrivialPoints_baseChange_iff`
transport the remaining group conditions to the completion.
`IntegralModelCompletions.canonicalModelData_specialFibre` gives the connected
reductive special fibre of the completed model. The [local model argument](TamagawaMomentModel.md)
now yields the moments for the rational points of the base change. Pull them
back along the inverse of `baseChangeCoeffContinuousMulEquiv` to obtain the
same conclusion on the specified place group. This contradicts the choice of
place and proves frequency for the cofinite filter.
