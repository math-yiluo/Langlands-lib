# Canonical weights of central Hecke tests at a compact open level

`FixedLevelStatement` specializes the block construction of
`OperatorNormalization` to the central Hecke space. Its mathematical
origin is the weighted trace in Arthur, *Canonical normalization of
weighted characters and a transfer conjecture* (1998), §2, pp. 4–8,
(2.3)–(2.4), Lemma 2.1 and Proposition 2.3. The finite level reduction
here is a consequence of the operator construction and central lifting.

Let \(G\) be second countable, locally compact Hausdorff and totally
disconnected, with closed central subgroup \(Z\) and smooth unitary
character \(\zeta\) of \(Z\). Use Haar measures on \(G,Z\) and a compatible
quotient measure as in `IsCompatible`, with regular right invariant Haar
measure on \(Z\). Each \(f\) in `NonarchimedeanHecke` admits a compactly
supported continuous lift \(F\) under `CentralLift.project` and is
bi-invariant under some compact open \(J\).

Fix any such \(J\). For a strongly continuous unitary representation
\(\rho\) on \(H\) of central character \(\zeta\), suppose \(V=H^J\) is
finite dimensional. Write \(P\) for its orthogonal projection `project`.
Then `integrated` gives
\[
 I=\int_G F(g)\rho(g)\,dg
\]
by integration on vectors. The operator is independent of the lift,
is trace class and satisfies \(PI=I\).

Use a root set, Levi space, subset of roots with nonzero restrictions,
opposite pairs and unitary identifications \(N_S\) with rank-one transitions
as in `OperatorNormalization`. At a base parameter \(x\), suppose
\(\Lambda\mapsto N_S(x+\Lambda)v\) is real analytic at zero for every
chamber \(S\) and every \(v\in V\). Then
\(N_S(x)^{-1}N_S(x+\Lambda)P\) is analytic there in operator norm. The
weighted chamber sum of `canonicalBlock` with right factor \(P\) and
left factor the identity converges in norm on approach to zero through
`regular`. For its limit \(W\), the product \(WI\) is trace class and
\[
 \operatorname{tr}(WI)=\mathrm{canonicalWeight}(T,x),\qquad
 T_y(S,\Lambda)=\operatorname{tr}\big(N_S(y)^{-1}N_S(y+\Lambda) I\big).
\]
For \(a=\mathfrak a_G\) one has \(WI=I\). The statement assumes the
representation and analytic intertwining data at the chosen level.
