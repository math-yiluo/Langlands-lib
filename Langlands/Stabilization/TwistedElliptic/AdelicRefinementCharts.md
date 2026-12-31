# Compatible charts for adelic stabilizers

`projectedMatrix` evaluates an ambient representation after a field-valued
projection of the adeles. `ModelsAt` expresses the identification of the
one-place subgroup with the points of the chosen local model. The projection
and the central inclusion preserve support at a place. The full preimage
equality for stabilizers ensures that these maps restrict to the required
subgroups. Injectivity of the inclusion follows from its being a closed
immersion.

For each representative, apply `exists_adaptedModelCharts` using the
infinitesimal preimage property. Functoriality of the evaluated matrices gives
the derivative inputs for both maps. The torus parameters and insertion map
are independent of the representative, so the two charts have the very same
fibre slice. The origin gives the identity in this slice.

For the quotient models, compose one untwisting isomorphism with the inverse
of the other over the tensor product of the local field with the algebraic
closure. The tangent spaces there have equal rank, which identifies the
numbers of quotient parameters. Their ambient conjugation is given by the
projection of the inverse first representative times the second, evaluated
over that tensor product. `AdaptedTangents.related` gives both matrix
comparisons, and `Chart.density_mul_of_kernelBlock` cancels the common
determinant. Together with the slice property this proves `compatibleSlices`.
