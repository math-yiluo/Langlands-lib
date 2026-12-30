# A polynomial bound on the joint boundary span

`HasPolynomialProfileModes` concerns profiles $p_i(y,t)$ with spectral values $s_i$ on a common measure space. Each profile has a finite expansion in decaying exponentials at every real time, with equality almost everywhere in $y$. Coefficients in $L^2$ are indexed by real thresholds $q$, with $q=s_i+r_i(q)^2$ whenever the coefficient is nonzero. Different thresholds are orthogonal across the whole family. For $L\ge1$ one finite-dimensional space of dimension at most $CL^k$ must contain every coefficient of every row with $|s_i|\le L$.

## Transfer from the induced space

`HasPolynomialProfileModes.of_decay` starts with `HasDecayingEigenSections` at a common bound $d$ on the rates. The proof applies `boundarySection_gram` to all pairs $(i,q)$ at once. The resulting vectors are smooth eigenvectors fixed by the given compact open level, with the same Gram matrix as the boundary coefficients. Hilbert–Schmidt tests for the realized induced action give orthogonality and the dimension bound by `HasHilbertSchmidtTests.gramBound` in `LowEigenblocks`.

For a supported threshold and $|s_i|\le L$,

$$
|q|\le |s_i|+r_i(q)^2 \le L+d^2\le (1+d^2)L.
$$

Increasing the spectral cutoff in the induced estimate by the factor $1+d^2$ preserves the polynomial degree. Coefficients outside each row's support are zero.

`HasPolynomialProfileModes.of_inducing` applies `InducingTraceProof` to the discrete trace-class hypothesis on the Levi. It uses one realization of the induced action for the entire family. `MaximalFaceDecay` supplies the eigensections from the radial expansions, assuming the two scalar ray bounds, smooth induction and boundary restriction.

## Application to a maximal parabolic

`IsMaximalFaceCompact.polynomial_modes` applies the transfer to represented rows with vanishing lower constant terms. The common frame is adapted, the level lies in the chosen compact subgroup, and the height equation is assumed at a positive speed. `MaximalFaceRadial` gives the expansions under `CuspidalHeightSectionStatement`. For the standard inducing parabolic the measure on the boundary agrees with `leviCompactMeasure`. The joint estimate therefore gives `HasPolynomialFaceModes` by `MaximalFaceModes`. Trace class on this Levi and the two ray bounds with a common exponent remain hypotheses.
