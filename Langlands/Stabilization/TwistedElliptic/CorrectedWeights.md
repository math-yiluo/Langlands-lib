# Changing the weights in the corrected comparison

`Corrected.Normalized` gives the Kottwitz–Shelstad and Mœglin–Waldspurger versions of the **same fixed-family equation** as `Corrected.Comparison`. Its stable value at an index $A$ is the one in `CorrectedEllipticStabilization`,

$$s_A= ST_A^{\mathrm{base}}(g_A)+\tau(H_A)\sum_{z\,\mathrm{additional}}
  \frac{O_z(g_A^{\mathrm{av}})}{\widetilde\iota_{H_A}(z)}.$$

Here the denominator denotes `classIndex` from `EndoscopicIndex`, the number of Galois-fixed cosets of the stable centralizer in the full geometric centralizer at the chosen representative. The two inner series are required to converge separately. The matching after averaging uses the same measures and the same witnesses for the original and the additional terms as in `Corrected.Comparison`.

Write $T$ for `M.ellipticTrace Γ ω f` and $R$ for the sum of `M.term ω f` over the rational representatives. With $T=J(L)R$ as in Labesse (2004), V.1, Proposition V.1.2, pp. 523–524, the two equalities in `Normalized` are

$$\sum_A\iota_{\rm KS}(A)s_A=T,\qquad
  \sum_A i(\tilde G,G'_A)s_A=R.$$

Both use `HasSum`. The rational series also has its own summability clause. The coefficient conventions come from Labesse, V.4, pp. 528–529, Kottwitz–Shelstad (1999), Lemma 6.4.B and §7.4, pp. 114–115, and Mœglin–Waldspurger (2016), vol. 2, VI.5.1 p. 693 and VI.6.2 p. 706. Applying those coefficients to the enlarged distribution is a derived comparison. It does not assert that the extra terms occur in the printed formulas.

`weights` retains the base measures of each index and uses a `ComparisonWitness` for its global matrix datum. `comparison_iff` first rewrites convergence and the raw trace equality as one `HasSum`. `WeightedFamily.trace_iff` then applies $a(A)=\iota_{\rm KS}(A)=J(L)i(\tilde G,G'_A)$ to the full $s_A$. The proof leaves the matching and inner convergence clauses intact. `comparison_iff_movingHaar` gives a second version with right side $\rho T$ in the MW equation, where `MovingHaar.ratio_eq` gives $\rho=J(L)^{-1}$ for any chosen linear coordinates and additive Haar measure on the moving quotient. The separate factor $c(L,H_A)$ in the raw coefficient and the averages is unchanged.

`MatrixPairing.NormMark.corrected_iff` builds all coefficient witnesses by `NormMark.weightedFamily` from an aligned resolution, compatible embeddings, ambient markings, functoriality and arithmetic tests. These equivalences are local to the specified family. They neither construct such a family nor establish the initial comparison from translated matching.
