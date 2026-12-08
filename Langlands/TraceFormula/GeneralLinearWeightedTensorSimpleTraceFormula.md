# Weighted simple trace formula for smooth adelic tensors

`GeneralLinearWeightedTensorSimpleTraceFormulaStatement` concerns a tensor \(f=a\otimes b\) on
the adelic \(\mathrm{GL}_n\) of a number field, with \(n>0\). The archimedean kernel \(a\) is
smooth with compact support. The finite kernel \(b\) is locally constant with compact support.
Its support projects to regular elliptic elements at a finite place \(v\). The hypothesis on
radicals requires that every tensor with finite factor \(b\) have vanishing integrals over the
rational parabolic radicals on all two-sided translates. The character \(\omega\) is continuous,
circle-valued and trivial on the positive rational subgroup. The input operator \(M\) acts by
multiplication by the induced character on the positive rational quotient.

The full integrated operator \(R(f)\) is trace class and has cuspidal range. The trace of the
trace-class composition \(R(f)M\) has an expansion over distinct rational norm-one conjugacy
classes regular elliptic at \(v\). The expanded test is the positive-factor average of \(f\)
in the product Haar normalization. A term with nontrivial restricted character on its
centralizer is zero. Every other term is the centralizer covolume times a weighted orbital
integral, for all compatible centralizer quotient measures.

`generalLinearWeightedTensorSimpleTraceFormula` uses
`CompactSmoothAdelicGLTest.exists_eq_sum_convolution_subgroupIndicator` to express the tensor
as finitely many convolutions. Each right factor retains \(b\), so the supplied radical
vanishing applies. Each convolution still has finite factor \(b\), which gives the support
condition for `generalLinearSimpleWeightedTraceFormula`. The Hilbert–Schmidt theorem for
positive rank supplies the cuspidal bounds for the two factors. The image of each right factor
is cuspidal and the left factor preserves that subspace.

The integrated operators and the weighted traces add over the convolution pieces. To identify
the full geometric test, `integrable_comp_positivePointMap_mul` justifies interchanging the
positive-factor integral with the finite sum. `simpleWeightedGeometricExpansionSum` then
combines the orbit terms using that the weight is trivial on the rational norm-one subgroup.

The weighted orbital terms and covolume factors come from Henniart–Herb,
*Automorphic induction for GL(n) (over local non-archimedean fields)*, Duke Math. J. 78 (1995),
§7.3, printed p. 164. The smooth tensor statement follows from the Library's convolution
formula and the finite-sum argument above.
