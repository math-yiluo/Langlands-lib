# Conjugation of a weighted orbital term

Let \(G\) be a Hausdorff, locally compact, second-countable topological group with its
Borel σ-algebra. Suppose \(\delta'=y^{-1}\delta y\) for \(y\in\Gamma\), where
\(\Gamma\) is the discrete rational subgroup. The weight character \(\omega\) satisfies
\(\omega(y)=1\) and is trivial on the centralizer of \(\delta\), hence also on the
centralizer of \(\delta'\). The product of the rational covolume and the weighted orbital
integral agrees at the two elements for any two compatible triples over the same
left-invariant ambient measure. This is the conjugation and measure invariance of the
weighted geometric summand in the Henniart–Herb trace comparison.

The proof applies `orbitalTerm_eq_of_isConjugate` to `orbitWeight` for the first
element. The orbit weights for the two elements agree there because the new
conjugator \(x\) corresponds to \(yx\) and \(\omega(yx)=\omega(x)\).
