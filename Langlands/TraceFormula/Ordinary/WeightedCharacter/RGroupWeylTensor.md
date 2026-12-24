# Tensor factors of regular common-Levi comparisons

The comparison between two parabolics with the same Levi acts on a
product-induced coefficient space. On its generic locus its compact model
`ActualCommonLeviCompactTensor.compactComparison` is the tensor product of a
continued forward operator and the transported inverse reverse-dual operator.
The two separate formulas involve conditions on the parameter. The regular
extension specifies a value for the combined operator on every unitary fiber.

`RGroup.WeylTensorStatement` is an internal consequence of this regularity
and generic agreement. Fix the actual common-Levi data of
`ActualCommonLeviCoherence.IsActualNormalizedComparison`, including an
irreducible square-integrable inducing object modulo the specified central
subgroup, compact factorizations for the two parabolics and a comparison
family satisfying the standard-operator specification. At **each** unitary
parameter, the comparison has the form $f\otimes g$ for some pair of linear
maps. Here `MapsTensorFactors` means that on every pure tensor $v\otimes w$
the image is $f(v)\otimes g(w)$ under the stated tensor identifications.
These identifications are `ActualCommonLeviTensor.tensorEquiv` for the
induced twist and the induction of its smooth dual in the positive-Levi model.

This factorization concerns one value at a time. It asserts neither a
regular choice of the two factors nor a normalization of the scalar
ambiguity between them.
