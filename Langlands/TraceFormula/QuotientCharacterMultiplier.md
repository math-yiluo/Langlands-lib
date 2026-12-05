# Unitary character multiplication on a left quotient

Let \(\Gamma\) be a subgroup of a topological group \(G\). A continuous unitary
character \(\omega\) of \(G\) that is trivial on \(\Gamma\) defines a continuous
weight \(w(\Gamma x)=\omega(x)\) on the left coset space. For any Borel measure
\(\nu\) on this space, `quotientCharacterMultiplier` is the complex linear
isometric equivalence of \(L^2(\Gamma\backslash G,\nu)\) given by multiplication
by \(w\). Its inverse is multiplication by \(w^{-1}\). The two representative
formulas are almost-everywhere equalities.

`QuotientCharacterMultiplierCovarianceStatement` asserts that when positive
right translation preserves \(\nu\), the multiplier satisfies
\(R(g)M f=\omega(g)M R(g)f\) for every \(g\) and \(f\).

The construction uses the quotient topology and the norm-one property of the
weight. The latter preserves the pointwise norm and therefore the \(L^2\) norm.
The two products with the reciprocal weight equal the identity on representatives.
For covariance, the proof pulls the multiplier's representative formula back
along the measure-preserving translation and uses \(w(\Gamma xg)=w(\Gamma
x)\omega(g)\).

These are the quotient operator identities underlying the use of determinant
characters in the weighted trace comparison of Henniart–Herb, *Automorphic
induction for GL(n) (over local non-archimedean fields)*, §8. The construction
uses the positive right-translation convention of `QuotientRightRegular`.
