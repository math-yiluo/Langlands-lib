# Adding places in the split SL₂ torus contribution

This is a rank-one consequence of the outside factor splitting in
J. Arthur, *A stable trace formula I. General expansions* (2002), §3,
pp. 42–45, (3.7)–(3.10) and Lemma 3.2, applied to the inner sum after
(3.14) on pp. 47–49. In the notation of `OutsideSplitTwoTerms`, let
$V\subseteq S$ be finite sets of finite places and keep the number field,
unitary Hecke character $\chi$ and real twist $x$ fixed. Write $r_V(x)$
for `outsideAt χ V x ⊥` and $c_{V,S}(x)$ for `correctionAt χ V S x ⊥`.
The latter comes from the finite determinants on $S\setminus V$.
Both densities are extended by zero for $\chi$ ramified outside $V$.

For $\chi$ unramified outside $V$, `outsideAt_add` proves

$$r_V(x)=r_S(x)+c_{V,S}(x).$$

`convolution_two_levis` is the general calculation for a Levi interval
with two distinct elements. In `convolution_main` the first term comes
from the central space paired with the whole space. In the remaining row
the diagonal coefficient vanishes by `eq_central_of_self`. Symmetry of
`measureFactor` and `dCoeff_centralSpace_self` give coefficient one for
the reversed pair. In the split example the two spaces are zero and the
axis. The outside value at the axis is one by `normalizing_self`.
Splitting at the axis itself has a singleton Levi interval, so it forces
the finite correction there to be one as well. Splitting at zero now
gives the displayed identity. Subtraction for three nested sets yields
`correctionAt_trans`.

`correctionAt_estimate` applies `changeTerm_estimate` to the reversed
pair. The outside factor at the larger level and the volume factor are
both one when $\chi$ is unramified outside $V$. In the other case the
finite correction vanishes identically. Thus `addedWeight`, the density
$c_{V,S}$ for each class at the given radius, satisfies the analytic
estimate on the full twist line for every class.

For the trace pairings take the norm-one test, maximal compact data,
cocharacter basis, ambient Haar and additive Haar measures of
`OutsideSplitTwoTerms`. Assume every class visible to the test at this
radius is unramified outside $V$. Only this finite set contributes to the
sum. `traceAtPairing_eq_add` uses `traceAt_absolute` for integrability of
the summands and integrates pointwise addition on these classes.
`traceAtPairing_change` gives the ordinary trace pairing with $r_V$ as
the sum of those with $r_S$ and $c_{V,S}$. `addedPairing_trans` says the
integrated correction from $V$ to $U$ is the sum through any intermediate
$S$. These ordinary trace statements require no ray comparison.

With `HasAxisRaysAt`, `mixedAtPairing_change` gives the same additive
correction for a fixed family of chamber operators. Indeed, in the
two-term formula the weighted trace with scalar one is unchanged. The
result describes changing just the outside factor. Identifying the
corresponding change of local intertwining operators is a separate issue.
