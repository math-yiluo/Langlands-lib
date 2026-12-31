# Regular parameters adapted to the central sequence

Let $J$ and $I$ be the source and quotient models, with tangent images related
by full preimage. Fix regular parameters for the kernel torus over the ground
field and for both models over the local field. The torus and the two models
have injective differentials into the corresponding ambient Lie algebras.
`split_model` applies `exists_adaptedParameters` to these differentials composed
with the tangent identifications of the three parameter spaces. Surjectivity
and exactness come from the ambient central sequence.

For `exists_adaptedModelCharts` the point identifications realize the two
closed representations on the models. The strict matrix differential for the
kernel is computed by restricting the source representation to the torus. To
differentiate the projection of the source chart, restrict the target
representation along the projection and then evaluate it on the source model.
The two properties of the change of coordinates identify these derivatives
with the restrictions required by `adaptedCharts`.

This gives charts with nonzero trace determinants and a common fibre slice
on small balls. Evaluating their differentials on the two parts of the
standard basis yields `AdaptedTangents`. Its first columns are the fixed
kernel vectors, and the other columns lift the target basis. This description
retains the Lie vectors before applying the matrix differentials.
