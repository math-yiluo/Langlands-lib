# From compact profiles to the scalar translate estimate

The auxiliary predicates isolate two quantitative hypotheses in the compact truncation argument for `LevelSelectedTranslateEstimateStatement`.

* `HasPolynomialProfileBound` bounds the dimension of a subspace of $D$ fixed at a given finite open level, all of whose scalar compact profiles belong to a given finite-dimensional function space $E$. The constants $M,e$ in $M(\dim E)^e$ may depend on the level.
* `HasRapidProfileApproximation` gives measurable approximants $a_n$ to the infinite factor $f$, agreeing with it off a common compact set. For any requested exponent $r$, the uniform error is at most $C/(n+1)^r$. The functions $k\mapsto a_n(k^{-1}y)$ for all $y$ lie in a common space $E_n$ of dimension at most $B(n+1)^d$. The exponent $d$ is independent of $r$.

`translateSpace_relation` rewrites a pointwise dependence as a vanishing relation by adjoining a term with coefficient $-1$. The single-translate special case gives `translateSpace_fixed`. For `translateSpace_profile`, apply `Langlands.Analysis.exists_interpolation` on $E$ to express each translate as a linear combination of finitely many fixed translates. The same identity then holds on each vector of the translate space. Applying any continuous linear functional gives a linear combination of the interpolation functions in $E$.

`hasTranslateEstimate_of_profiles` first disposes of almost everywhere zero tests. For all other tests `exists_restricted_weight` gives a continuous weight $w$ and one open finite level. Choose $r=de+2$ and multiply the infinite approximants by the unchanged weight. The finite level fixes every vector in the resulting translate space, and archimedean translation preserves the weight, so the scalar compact profiles of those vectors lie in $E_n$. The dimension bound becomes $M B^e(n+1)^{de}$.

For the error, `exists_integrable_majorant` supplies an integrable $u\ge 0$ bounding $|w|$ above the compact set where the infinite functions may differ. `weighted_error` bounds the absolute error by $Cu/(n+1)^r$ everywhere and proves its integrability. Subtraction from the original integrable product proves integrability of the approximant. Integration gives the claimed estimate with constant $C\int u$.
