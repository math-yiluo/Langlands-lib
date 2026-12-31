# Analytic extension of the half-shifted trace

`GalleryTraceStatement` works with `GalleryModels` for a connected reductive group over a nonarchimedean local field. It assumes a split component of the parameter Levi, `GalleryCompact`, a root set on a Levi space, and `GalleryArrangement` with vertices $J(S)$ and parameter coordinates $L$. Choose a base chamber $P$ and normalized pairs $D_S$ from $J(P)$ to $J(S)$. Write $N_S(p)$ for the completed unitary family at $Lp$, and $m_S(p)$ for its rational intertwining weight. Assume the test operator family $I$ on the completed base picture satisfies `TraceChambers.AnalyticFactorization` for these unitaries.

The normalized trace weight $W(x)$ is the weighted limit of the chambers
$$
  d\longmapsto\operatorname{tr}\big(N_S(x)^{-1}N_S(x+d)I(x)\big).
$$
It is real analytic on the full real parameter space. When the Levi space is the central space, $W(x)=\operatorname{tr}(I(x))$.

The common regular locus $O$ of all pairs is dense and open. For $x\in O$, write $A_S$ for the raw operator in the same coordinates. The chambers
$$
 B_S(x,d)=\operatorname{tr}\big(A_S(x)^{-1}A_S(x+d)I(x)\big)
$$
and the chambers obtained by multiplying them by
$$
 \frac{m_S(x+d/2)}{m_S(x)}
$$
are smooth family germs at $d=0$. The latter have weighted limit $W(x)$, and $W$ is the unique continuous extension of these limits. The total maps `rawInv` and `raw` give trace-class products with the test at all arguments. Their interpretation as inverse and forward unnormalized intertwiners uses regularity, as in `GalleryRegularStatement`.

This is the trace comparison with the canonical half shift in Arthur, *Canonical normalization of weighted characters and a transfer conjecture* (1998), §2, derived here from `GalleryTwistsStatement`, `GalleryHalfStatement` and `TraceChambersStatement`. The result is conditional on the stated model and test hypotheses. It does not assert that every Schwartz test satisfies the factorization.
