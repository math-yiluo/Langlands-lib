# Isolation of a rational Galois orbit by restriction of scalars

Henniart–Herb §§8.4–8.7 isolate a rational orbital contribution by
localizing at a finite place. For compact tests whose local matching
uses the restricted classes, the natural cutoff is on the coefficients
of the characteristic polynomial after restriction of scalars.

For a cyclic extension of number fields,
`cyclicInductionRationalOrbitIsolation` starts with a compact upper adelic
set whose component is regular elliptic at the cutoff place. The
upper-to-lower group homomorphism at that place agrees with restriction
of scalars on rational points. The chosen upper rational element is
regular elliptic and its restriction is regular semisimple. In any open
neighborhood of its localized restriction coefficients, the theorem
gives a compact clopen neighborhood. An upper rational element with
an adelic conjugate both in the compact set and in the cutoff must be
rationally conjugate to a Galois conjugate of the chosen element.

The proof uses finiteness of the rational classes meeting the compact
set, removes the finitely many competing restriction coefficients and
uses injectivity of the base field embedding to recover equality of
rational polynomials. Regularity converts that equality into rational
conjugacy of the restrictions. The cyclic restriction conjugacy lemma
then identifies the Galois orbit of the upper class.

`areWeightedTransferMatching_cutoff_coefficients` applies the same
coefficient cutoff to both members of a locally weighted matching
pair, using the given continuous embedding on the upper member.
The cutoff is constant on each of the two orbits being compared, and
the values of the cutoff there coincide. Thus the original orbital
integral equality gives the equality of the cut integrals.

Reference. Guy Henniart and Rebecca Herb, *Automorphic induction for GL(n)
(over local non-archimedean fields)*, Duke Mathematical Journal 78 (1995),
131–192.
