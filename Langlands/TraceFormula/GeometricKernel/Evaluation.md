# Evaluation of the geometric polynomials

The geometric evaluation at an arbitrary truncation parameter is a complex
linear functional on the two-sided adelic test space, **assuming**
`Ordinary.Truncation.Data.HasExpansion` for the specified based action,
character and degree. The statement applies to the total kernel and to
each coarse class. Taking the Weyl origin gives the corresponding geometric
values. The construction uses the ambient tests averaged over the positive
split centre in `Data.integrated`.

`GeometricKernel.tests` is the submodule of functions satisfying
`AdelicGroupPoints.IsAdelicTestFunction`. The zero and sum lemmas come from
`Global.AdelicTestFunctionCompactAverage`. Scalar multiplication preserves
the same finite stabilizers, smoothness on infinite plots and compact support.

`Data.continued` applies `Truncation.Chamber.polynomial` to the integrated
kernel. The remaining results are direct consequences of the chamber
uniqueness argument in `TruncationPolynomial` and the uniform assertions in
`GeometricKernel.PolynomialStatement`.

* Apply the expansion with the compact topological support as the bound.
  Uniqueness identifies the resulting polynomial with `continued`. This
  proves `HasExpansion.continues` and gives invariance under translation by
  a vector annihilated by all simple roots in `HasExpansion.translate`.
* For two tests use the union of their topological supports. The integral of
  \(af+g\) agrees sufficiently deep in the chamber with the corresponding
  combination of integrals. Closure of continuation under scalar multiples,
  addition and eventual equality identifies the two polynomials. Taking two
  zero tests gives preservation of zero. Evaluation now gives the linear
  map `HasExpansion.evaluation`. By `Data.integrated_congr`, two tests with
  identical central averages give identical evaluations.
* For a compact support bound use the finite set from the expansion. Outside
  that set the zero polynomial continues each class integral. The finite
  sum of the class polynomials continues the full integral, so uniqueness
  gives `HasExpansion.class_sum` as an equality of functions on the whole
  parameter space. Applying this identity to a parameter gives
  `HasExpansion.evaluation_hasSum`, with finite support for each test.
