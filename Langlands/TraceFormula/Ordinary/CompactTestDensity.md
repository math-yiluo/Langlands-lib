# Compactness from approximation by compact-finite tests

Let \(U\) be the inverse image of the adelic maximal compact \(K\) in the
infinite adelic group, with inclusion \(j\) into the full adelic group.
For a smooth compact test \(t\) with closed support \(S\),
`compactTranslateSupport` is \(D=j(U)S\cup S\). This compact set controls
both \(t\) and every left average of \(t\) over \(U\).

`exists_leftCompactFinite_L1` applies `Arch.mem_closure_kernelAverage`
and `dense_finiteWeights_of_haar` to the continuous kernel
\((u,x)\mapsto t(j(u)^{-1}x)\) on \(U\times D\). For \(\varepsilon>0\),
a weight with finite left translate span gives a smooth left compact-finite
average differing from \(t\) uniformly on \(D\) by at most
\(\varepsilon/(1+\operatorname{vol}D)\). Both functions vanish off \(D\),
so the integral of the absolute difference is strictly below \(\varepsilon\).

`discreteAction_dist_le` bounds the operator distance by this integral.
It writes the difference of the integrated actions as the action of the
difference and uses the contractivity of inclusion and orthogonal projection.

`canonicalCompactTests_of_iwasawa` passes from `LeftCompactFinite.compact`
to every smooth compact test by norm closedness of the compact operators.
Its assumptions include a maximal split torus with generic cocharacter,
Iwasawa decomposition for the corresponding minimal parabolic, compatibility
of the compact with the positive torus for every indicated Siegel setup,
positivity of the dimension parameter of the induction data and a norm-one
Lie atlas. This is a deduction from the compact group approximation and
discrete spectrum results above.
