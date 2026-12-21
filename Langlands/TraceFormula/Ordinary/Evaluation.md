# Ordinary evaluation on the norm-one test space

`Ordinary.Truncation.restrictions` is the range of the linear restriction
map from the two-sided adelic test space. Its elements are functions on
\(G(\mathbb A)^1\). The linear map `liftTest` multiplies such a function
in product coordinates by the mass-one weight of `GeometricKernel.SmoothLift`.
The existence of an ambient representative and `fibreLift_isTest` prove
that this extension belongs to the adelic test space. `average_liftTest`
proves that central averaging followed by restriction recovers the input.

For ordinary truncation data `D`, assume
`D.HasExpansion D.identityAction 1 D.degree`. Then `Data.normOneEvaluation`
is a complex linear functional on this range, for the whole kernel or a
single coarse class. It is the composite of `liftTest` and the evaluation
of `GeometricKernel.Evaluation` at the Weyl origin. Its value on the
restriction of any ambient test \(f\) is `D.valueOn s f`, hence `D.value f`
for the total kernel. The proof uses `Data.truncated_eq_fibreLift` to
identify the truncated integrals for the two choices of mass-one weight.
The polynomial selector therefore returns the same function in both
constructions. `polynomial_continues` gives agreement of this polynomial
with the ordinary truncated integral sufficiently deep in the chamber.

`normOneEvaluation_hasSum` specializes the class sum to the lifted test.
More precisely, `polynomial_class_sum` and `value_class_sum` give a single
finite set of classes for all ambient tests whose **restrictions** have
support in a given compact set. Apply `exists_support_fibreLift` to this
set, invoke the ambient polynomial sum on the resulting compact bound,
then evaluate the function identity at the origin. This uniformity does
not require a common bound on the supports of the original representatives.
