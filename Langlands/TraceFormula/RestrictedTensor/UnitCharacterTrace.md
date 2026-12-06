# Restricted tensor trace for a character trivial at infinity

`UnitCharacterTraceFactorization` gives the trace of the integrated operator for a factored adelic test followed by a character intertwiner `I`. For all finite sets containing the exceptional set and all tests satisfying the stated integrability and archimedean trace class conditions, the composite is trace class and has trace

\[
  c\,\operatorname{tr}\sigma(f_\infty)
       \prod_{p\in\mathrm{places}}\operatorname{tr}\bigl(\rho_p(f_p)A_p\bigr).
\]

The coefficient `c` is nonzero and independent of the test and its finite set of places. Here `σ` is the action at infinity on the unit space, `ρ_p` are the finite-place actions, and `A_p` are their character intertwiners. The unitary operator giving `I` and the local intertwiners have covariance in the convention `ρ(g) A = χ(g) A ρ(g)`. The proposition and its proof give the factored character-weighted spectral contribution used in Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean fields)*, §8.10.

`unitCharacterTraceFactorization` assumes the rank-one unit data from `Twisted`, open local character kernels, and triviality of the adelic character both at infinity and on the full compact tail. The local intertwiners fix the specified unit vectors outside the enlarged exceptional set. The unit action at infinity is assumed topologically irreducible. The measures and subgroups satisfy the hypotheses for the unweighted restricted tensor factorization.

The proof uses the open local kernels to preserve smooth finite rank under the local intertwiners and their inverses. The local Hecke operators satisfy the required conjugation equations by `localOperator_characterTwist`. Triviality on the full compact tail means that `I` and its inverse preserve the tail fixed space, so `I` commutes with the orthogonal projection onto it. Triviality on each integral subgroup in that tail gives invariance of the modified rank-one functional. Its value on the unit vector is one, so its rank-one operator agrees with the original normalized Hecke projection.

The finite-stage composition of the compressed intertwiner and the similarly compressed inverse is the identity on the unit space. The compressed intertwiner commutes with the action at infinity because the character is trivial there. The bounded Schur lemma gives a scalar, and its right inverse on the nonzero unit space makes the scalar nonzero. The trace formula of `Twisted` then gives the displayed identity with this scalar times the positive measure normalization as its coefficient.
