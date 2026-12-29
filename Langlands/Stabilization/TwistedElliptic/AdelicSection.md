# From local solubility to an adelic point

Let \(X\) be a smooth, quasi-compact, separated, geometrically connected
scheme over a number field \(F\).
[`Global.nonempty_numberFieldAdelePoints_of_local`](../../Shimura/PEL/HarrisKottwitzAdelicTransporterPoints.md)
shows that if \(X(F_v)\) is nonempty for every place \(v\), then
\(X(\mathbb A_F)\) is nonempty. This is the existence assertion needed
when passing from local trivializations of a torsor to an adelic one.
There is no assertion that an arbitrary family of local points comes from
an adelic point.

To obtain the factors, use `exists_numberFieldSmoothConnectedModel` to spread
out \(X\) over the \(S\)-integers. Applied to the structure morphism of
this model, `numberFieldComponentAlmostAllIntegralPointLifts` with
`uniformLangWeil` supplies integral points outside a finite enlargement
\(T\) of \(S\). At infinity and at the places in \(T\), the generic fibre
isomorphism and `ringPointBaseChangeEquiv` turn the given completion
points into points of the model over the completion fields.

`AdelicSection.ofFactors` assembles a family of such points at any fixed
level above \(S\) for a quasi-compact model with the given generic fibre.
Quasi-compactness gives compactness of the model over the affine base.
Thus `productPointMap_surjective` gives a point over the product of the
local rings and fields at level \(T\). Transport along
`FixedModelLocalProduct.numberFieldFactorAlgEquiv` and then
`GeometricLocalTensor.fromLevel` gives a point of \(X\) over the adeles.
