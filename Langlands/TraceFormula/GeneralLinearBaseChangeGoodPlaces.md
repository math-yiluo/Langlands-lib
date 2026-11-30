# Integral rational matrices at almost all finite places

`eventually_map_mem_localIntegers` puts the image of a rational matrix
in `GL_n(L)` in the integral subgroup at almost every finite place of
`K`. Clearing an integer denominator reduces each coefficient to an
element of `𝓞_L` times a scalar in `K`. The restricted product
integrality of the scalar gives the claim for every entry of the
matrix and its inverse.

`eventually_integral_separable` also preserves separability over the
valuation subring for a matrix over `K` with separable characteristic
polynomial. The proof puts the entries, inverse entries and all
coefficients of a Bézout identity for the polynomial and its
derivative in the local integers away from a finite set.
`baseChange_mem_localIntegers_iff` uses that the generators of
`localIntegers K L v` are integral over the base valuation subring
and that a valuation subring is integrally closed in its field. This
gives both descent of integrality and the ordinary integral
conjugacy input at good places.
[Local integral model](GeneralLinearBaseChangeLocal.md)
[Integral conjugacy](IntegralCentralizerCoset.md)
