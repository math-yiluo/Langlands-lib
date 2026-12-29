# One-sided unfolding of a truncation tail

Write $\Delta$ for the simple roots. A proper subset $S$ indexes a standard proper parabolic $P_S$. Write $\kappa_S^T g$ for its constant term multiplied by Arthur's chamber cutoff. On the norm-one quotient the result of `IsCanonicalTruncation.unfold_one_side` is

$$
\langle u,v-\Lambda^T v\rangle =
\sum_{S\subsetneq\Delta} -(-1)^{|\Delta|-|S|}
\int_{P_S(F)\backslash G(\mathbb A)^1}
\kappa_S^T g(x)\,\overline{f(x)}\,dx .
$$

The functions $f,g$ are measurable locally bounded rational-invariant representatives of the canonical Hilbert vectors $u,v$ under norm-one pullback. The measure in each summand is the Haar quotient measure for the rational parabolic subgroup. `HasIntegrableCutoffPairings` assumes integrability of the product on each of these quotients. Square integrability of the two original vectors alone is not used to assert this hypothesis.

## Derivation

`sub_truncation_eq_proper_sum` splits the whole-group term from the finite sum defining Arthur truncation. Its periodization equals $g$, so the complement contains the negatives of the proper terms. Measurability and invariance of the cutoff kernels follow from the corresponding facts for constant terms and chamber cutoffs.

The projection on the canonical quotient agrees almost everywhere with truncation of $g$. Transfer the inner product by the norm-one isometry, expand the complementary projection, and leave $f$ untruncated. For each summand `integral_parabolicRationalPeriodization_mul_conj` gives integrability on the ambient quotient and unfolds the pairing using the integrability hypothesis on the parabolic quotient. This justifies integration of the finite sum even when parabolic supports overlap.

`maximalCutoffFaces` selects the subsets missing exactly one simple root. If the constant terms of $g$ at the other proper parabolics vanish, their integrands vanish identically. `IsCanonicalTruncation.unfold_maximal` then requires integrability only for the maximal proper parabolics. Their signs are all $+1$.
