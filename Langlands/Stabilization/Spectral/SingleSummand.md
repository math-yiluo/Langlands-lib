# One selected irreducible of multiplicity one

`SingleSummandStatement` gives the one-class case of the main term at fixed infinitesimal character and outside Hecke data in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206. It applies in particular when the only selected class is cuspidal. The calculation uses only irreducibility and multiplicity one, so the statement also covers other discrete classes.

Let $P$ be a closed irreducible subrepresentation of the canonical automorphic $L^2$, with a chosen unit vector. Assume `levelSelectedParts` consists precisely of the isotypic part of $P$ and the complex dimension of `multiplicity` is one. The dimension condition is on the space obtained by evaluating bounded intertwiners at the chosen vector. The selected closed span then equals $P$.

Take the integrable restricted test $f$ with the indicator of $K^V=\prod_{p\notin V} L_p$ outside the retained places. Let $U$ be a surjective complex linear isometry preserving $P$. In the ordinary case take $U=1$. The operator $T=R(f)\circ U$ sends $P$ into $P^{K^V}$, so its orthogonal compression there is its restriction. The selected class sum `CanonicalSelectedTrace.term` equals `SelectedTrace.fixedTrace` on $P$, the Library operator trace of that restriction.

The last clause addresses trace class separately. Given `SelectedTrace.HasTranslateEstimate` for $f$ on the selected space, its compression of $T$ is trace class and has the same trace. For smooth compactly supported archimedean factors this input is the conclusion of `LevelSelectedTranslateEstimateStatement` in `Langlands.TraceFormula.TwistedDiscrete.SelectionTranslateEstimateStatement`. The statement here makes no finite-dimensionality assumption on $P$ or $P^{K^V}$.
