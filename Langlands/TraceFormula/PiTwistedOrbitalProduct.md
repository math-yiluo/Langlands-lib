# Twisted orbital integrals on finite products

`piOrbitalProductConclusion_holds` constructs the centralizer and
compatible quotient measures for a finite product with componentwise
twist. It proves that the orbital integral of the product of the tests
is the product of their local integrals, and that the centralizer measure
has the product of the local masses on measurable boxes. The proof
induces on `m` for factors indexed by `Fin m`. The empty product is the
trivial group with its point mass. The step uses `Fin.cons` to identify a
binary product and applies `twistedOrbitalIntegral_product`, transporting
the box formulas through the same group equivalence.

`splitTwistedOrbital_product` applies the binary formula once more to
adjoin a complementary factor with a compact open unit indicator.
Under its coset condition this factor contributes the ambient unit
mass divided by the centralizer unit mass. These lemmas implement the
finite decompositions used for the orbital integral products in
Arthur–Clozel, I.4, and Henniart–Lemaire, II.6.3.
[Binary product](TwistedOrbitalProduct.md)
[Unit indicator](UnitTwistedOrbitalCoset.md)
