# Norm-one directions and the zero-frequency eigenvalue

`NormOneDirection` means that every rational character logarithm has differential zero on the given infinite adelic tangent vector at the identity. Fix a finite family $X$ of such directions. A `SmoothEigenrow` is a vector $y$ such that all coefficients $a\mapsto\langle y,\rho(a)v\rangle$ on the infinite group are smooth and
\[
 \left(1-\sum_i D_{X_i}^2\right)\langle y,\rho(\cdot)v\rangle(1)
 =s\langle y,v\rangle
\]
for all $v$, where the operator on the left acts on the coefficient before evaluation. The following are derived analytic facts for the discrete estimate in `EllipticRows`. The motivation is the use of an elliptic operator in Müller–Wakatsuki, *On the absolute convergence of the spectral side of the twisted trace formula*, arXiv:2607.18870v3, Theorem 11.1, around (11.1).

## Independence of the height frequency

`orbitD_infiniteTwist` chooses a closed matrix realization, then uses `normOneTangentFlow` to realize the given direction by a smooth one-parameter subgroup with values in the norm-one group. A unitary height twist is trivial on this subgroup. Differentiating its right translate along the curve therefore gives zero, using `canonicalHeightTwistSmooth` and uniqueness of derivatives. The product rule twice shows that the height factor passes through both directional derivatives, and its value at the identity is one. Thus `SmoothEigenrow.twist` gives the same scalar $s$ for every height functional. This argument concerns twists of a fixed representation by characters of the ambient group. It does not assert independence of relative inducing parameters.

## Lower bound and counting

For any finite family of directions, `orbitD_twice_nonpos` proves that the real part of the second directional derivative at the identity is nonpositive whenever the smooth function's real part has a maximum there. In a closed matrix realization choose a one-parameter subgroup with the prescribed tangent and differentiate the restriction twice. A positive second derivative would give a local minimum by the real second derivative test, since the first derivative vanishes. Together with the maximum this makes the function locally constant, contradicting strict positivity of its second derivative.

For an isometric representation and a unit row vector, Cauchy–Schwarz gives precisely this maximum for the self-coefficient, whose value at the identity is one. Consequently `SmoothEigenrow.one_le_re` gives $1\le\operatorname{Re}s$.

`EllipticRows.of_normOne` starts with bases of the selected spaces. The entry $s=0$ marks a row orthogonal to the fixed vectors at the chosen level. The other entries are smooth eigenrows at frequency zero. Assume every finite collection of these nonzero entries with $|s|\le R$ has cardinality at most $C R^b$ for $R\ge1$, counting multiplicity across labels. Give them mass one, the inactive rows mass zero, and all rows height $1+|s|$. Filtering out the zero entries gives `SpectralCounting`. On active rows $1+|s|\le 4|s|^2$ by the lower bound above. This constructs the data for `EllipticRows.traceNormEstimate` and `labelTraceBound_of_ellipticRows`. The choice of spectral bases and the polynomial count remain hypotheses.
