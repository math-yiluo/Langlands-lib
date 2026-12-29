# Bounding the trace pairing uniformly on an induction axis

This is an internal estimate for the integrals of Arthur, *A stable trace formula I. General expansions*, §3, pp. 47–49, (3.14)–(3.15). It applies also when the test in the integral is obtained by differentiation.

For an operator $S$ of rank at most $n$ satisfying $\|Sx\|\le c\|x\|$ with $c\ge0$, `HasTracePairingBound.of_finrank_le` proves trace class and
$$
|\operatorname{tr}(TS)|\le \|T\| n c.
$$
Factor $S$ through its range. By finite compression the trace of $TS$ equals the trace on that range of $ST$ restricted to the range. In an orthonormal basis each diagonal entry has absolute value at most $c\|T\|$ by Cauchy–Schwarz. Summing gives the inequality, including when the range is zero.

For an induced action, `InducingSections.norm_action_le` takes $c=\int |g(y)|\,dy$ by the norm inequality for the integral and unitarity. `SectionFamily.CompactModel.pairingBound` multiplies this integral by the dimension of a product of copies of the inducing profile space, one for each sample of the compact translates of $g$. Both the samples and the profile bound are chosen independently of the twist. Under `CompactModel` and `FiniteProfiles`, `uniform` combines `InducingSections.rank_bound` and the two inequalities above to give a trace pairing bound with this constant for every relative twist. `uniform_level` applies this to the lift of a level test at a spherical label.
