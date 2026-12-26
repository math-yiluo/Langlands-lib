# A half-line formula for rank-one tail pairings

Write $P=MN$ for the minimal standard parabolic of the canonical family `StandardParabolicFamily.ofMaximalSplitTorus`. Let $K$ be the chosen Iwasawa compact subgroup. The coordinate functions in this module come from `StandardParabolicFamily.exists_integral_parabolicQuotient_eq_split`.

* `rankOneBoundaryPoint` is $z(t,m,k)=b(t)mk$, where $b(t)$ has every relative coroot coordinate equal to $t$. There is just one coordinate in relative rank one.
* `rankOneDensity` is the real value $d(t)$ of the relative modular density at that coordinate vector.
* `rankOneBoundaryMeasure` is the measure $dY$ on $M(\mathbb A)^1\times K$ obtained from Haar measure restricted to the rational Levi fundamental domain and probability Haar measure on $K$.

Suppose $\Delta=\{\alpha\}$ and let $\omega$ be the corresponding fundamental weight. For a truncation parameter $T$ with disjoint minimal cutoff, let $P_S$ be the canonical orthogonal projection realizing truncation at $T$. If the pullbacks of $u,v$ are represented almost everywhere by the restrictions of locally bounded measurable rational-invariant $f,g$, then `exists_rankOneSplitIntegral` proves
$$
\langle u-P_Su,v-P_Sv\rangle
 = c \int_{\omega(T)}^\infty d(t)
 \int \overline{f_P(z(t,y))}\,g_P(z(t,y))\,dY(y)\,dt .
$$
Here $f_P,g_P$ are minimal constant terms and one positive real $c$ works for all such parameters, projections and input pairs.

The proof uses `IsCanonicalTruncation.unfold_tail_pairing` from `RankOneUnfolding` to supply the integral and its integrability on the parabolic quotient. The product is invariant by the adelic radical, so split integration applies. The chart height splits as the relative split vector plus the height of the Levi component. The weight gives the prescribed coordinate on the first and vanishes on the second by `minimalHeight_normOneLevi_mem` and `weightCoordinate_eq_zero_of_mem_corootSubspace`. The independence of the weight from the choice of reflection data permits arbitrary reflection data in the truncation. Consequently the two cutoffs both equal the indicator of $t>\omega(T)$. Evaluation at the unique relative simple root preserves product Lebesgue measure by `volume_preserving_funUnique`. This yields the stated half-line integral with its strict lower cutoff.
