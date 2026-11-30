# Product orbital integration with prescribed Haar measures

`Langlands.TraceFormula.twistedOrbitalIntegral_product_of_prescribedHaar`
applies to a topological group written as the direct product of two factors,
with a twist that acts componentwise. It starts with compatible measures on
the first factor and on the full group and gives the second quotient measure
for which the twisted orbital integral of a tensor is the product of its two
orbital integrals.

The proof uses `productHaarNormalization` to obtain the complementary ambient
and centralizer Haar measures. The latter uses the composition of the
isomorphism between the product of the centralizers and their product subgroup
with `twistedCentralizerProductEquiv`. The Weil formula gives a compatible
quotient on the second factor. `twistedOrbitalProduct` gives both compatibility
and the integral identity for the product quotient. Exact Haar normalization
and `IsCompatible.unique` identify this quotient measure with the supplied
full measure.

This is a two-factor measure comparison for the orbital-integral products
used in Arthur and Clozel, *Simple algebras, base change, and the advanced
theory of the trace formula* (1989), Chapter 1, §4, printed pp. 43–44.
