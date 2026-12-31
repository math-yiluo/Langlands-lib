# Differentiating the local models

For regular parameters on an affine group, the strict derivatives of the
entries of a representation assemble into a single continuous linear map
with matrix values. Evaluating it on any parameter vector gives the kernel
differential applied to the tangent vector of the regular parameters.

The representation on a local model is obtained by pulling back the ambient
representation to the local field and restricting it to the closed subgroup.
The differential formulas for restriction and pullback identify the resulting
linear map with the ambient differential composed with `modelLie`. This gives
`RegularParameters.strict_model`, which needs no faithfulness.

For a closed ambient representation the resulting representation of the
model is closed as well. In characteristic zero the tangent trace pairing
on the connected reductive model is therefore nondegenerate.
`RegularParameters.modelChart` transports the parameters to the given
topological subgroup and uses this nondegeneracy to obtain a chart with
nonzero Gram determinant and the indicated matrix derivative.
