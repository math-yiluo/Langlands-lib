# Coefficient conjugation on the positive adelic factor

The adelic Weil unit is fixed by the Galois twist. The tensor description
`AffineWeil.unitGroundPointsEquiv` sends the unit to coefficient extension,
and `TensorGaloisPoint.conjugate_extend` fixes this extension. A positive
point from a torus embedding through the Weil unit is therefore fixed.

`adelicAut_unitGaloisAut_normOneDecomposition` applies this identity to
the factorization of an adelic point as a positive point times a norm-one
point. It shows that the twist has the identity action on the positive
factor and the restricted action on the norm-one factor. This combines
the tensor description of coefficient conjugation with the central
norm-one splitting. [Norm-one decomposition](../Global/AdelicNormOneDecomposition.md)
