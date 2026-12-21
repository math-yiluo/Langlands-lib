# From a multiplicity line to a single fixed-vector trace

`singleSummand` proves [`SingleSummandStatement`](SingleSummand.md). The calculation concerns the $M=G$ contribution to the discrete spectrum in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206. It treats the restriction to the outside-level fixed vectors before the central determinant factor and Fourier integration.

## Recovering the unique copy

For a pointed irreducible $P$, `L2Factorization.lift` identifies its multiplicity space isometrically with the space of bounded intertwiners from $P$ into the ambient Hilbert space. Thus if the former has dimension one so does the latter. The inclusion of $P$ is an intertwiner and is nonzero because the chosen vector has norm one. It follows that every intertwiner is a scalar multiple of the inclusion. Every value of every intertwiner therefore belongs to $P$.

By `topologicalClosure_span_values_eq_isotypicPart`, the isotypic part is the closed span of those values. It is contained in $P$, since $P$ is closed, and contains $P$ by `le_isotypicPart`. This proves `isotypicPart_eq_of_multiplicity_one`.

In the canonical automorphic $L^2$, suppose `levelSelectedParts` at the given infinitesimal character and outside Hecke data consists solely of this isotypic part. The lemma `only_part` identifies its unique element with $P$ as a subspace. The closed span `SelectedTrace.space` of the selection is therefore $P$ itself.

## Evaluating the contribution

Let $U$ be a surjective complex linear isometry of the ambient space with $U(P)=P$. For an integrable restricted adelic test $f$, put $T=R(f)\circ U$, where $R(f)$ is the canonical integrated right action. The test is left invariant under the outside level $K^V$ by `CanonicalSelectedTrace.leftInvariant`. Since $U$ preserves the unique selected part, `CanonicalSelectedTrace.maps_fixed` gives $T(P)\subseteq P^{K^V}$.

The sum in `CanonicalSelectedTrace.term` runs over the selected parts preserved by $U$. It therefore has exactly one index. `tsum_eq_single` and substitution of equal subspaces reduce it to `fixedTrace` on $P$, the operator trace of the compression to $P^{K^V}$. This compression acts by restriction because of the range inclusion above.

Only the final implication uses `HasTranslateEstimate` for $f$ on the selected space. With this hypothesis, `CanonicalSelectedTrace.trace_eq` shows that the compression of $T$ to the whole selected space is trace class and identifies its trace with the trace on the fixed vectors of that space. Substituting the equality of the selected space with $P$ finishes the comparison.
