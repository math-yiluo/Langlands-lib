# The normalized discrete term on adelic tests

`Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete` implements the integrated regular-class expression of C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, printed pp. 1204–1206. The source uses a scalar multiple of a formal sum of representations. The Lean object `piDisc` retains the individual operators. Their weighted trace is `Operators.trace`. Thus there is no need to interpret a scalar multiple of a representation as a group action.

## Actions and selection

Fix a number field and a connected reductive group. Use $H=G(\mathbb A_F)$ with `Measure.haar` and the canonical automorphic $L^2$ of `RestrictionSplitCentre.canonicalMeasure`. `Datum` specifies an automorphism $\theta$, a character $\omega$, a twisted origin $a\theta$, and a continuous unitary character $\xi$ trivial on the norm-one subgroup and on the fixed positive split centre. On the positive split centre $\xi(\theta z)=\xi(z)\omega(z)$. The main action is `characterTwist` of the canonical right action by $\xi$. The datum includes a unitary $U$ satisfying twisted covariance for $\operatorname{Ad}(a)\theta$. The proof of `Datum.orbit` obtains measurability from continuity of the two factors.

A `Label` consists of the actual infinitesimal character $\nu$ for the smooth archimedean model and a complex function $c$ on $H$ used on double cosets away from $V$. Here $V$ lists the finite places in the test set, with the archimedean places implicit. `Label.parts` applies `selectedParts` using `ofInfinite`, the outside subgroup $K^V$ from the levels $L$ and `awayPoints`. It tests the two characters on irreducible constituents before the spectral shift. The test of the Hecke character only uses $c$ on the away subgroup. A family of labels for summation must use one extension per character, for instance extension by zero.

For the proper terms the input is a `ProperLevi.ProperTerms` family for the same $H,G(F),\theta,\omega,a$ and Haar measure. `selected` overrides all its selections with the same $\nu,c,L,V$ on its actual induced actions. These actions must already include the central normalization in the application. The operator on the right of the integrated test in each regular class is `twistOp`, the transfer followed by the intertwiner at zero.

## Height and measure

`Datum` uses a finite-dimensional real inner product space $A$ for the fixed height space. The inclusion has image $\ker(1-\theta_a)$ on the real dual of the rational character group, and the continuous projection $q$ is an invariant left inverse. The action $\theta_a$ has finite order and intertwines the logarithm $H_G$ with $\theta$. In coordinates for which the rational twisted origin has height zero put
$$h(g)=q(H_G(a)+H_G(g)),\quad \lambda_p(x)=-2\pi i\langle x,p\rangle,\quad
\delta=|\det(1-\theta_a\mid\mathfrak a_G/\mathfrak a_{\widetilde G})|^{-1}.$$
`Datum.test_apply` rewrites `CanonicalSelectedFourier.normalizedTest` as
$$f_p(g)=\delta\exp(\lambda_p(h(g)))f(g).$$
It uses symmetry of the real inner product and the formula for the real Fourier character. This puts the central determinant into every component exactly once. The norm of the phase is one, hence `Datum.integrable_test` applies to every integrable $f$ on $H$. The local application takes the adelic extension of the test with the outside projector in the chosen Haar normalization. The shift changes the away character to $c^V\otimes\lambda_p$ when viewed on the shifted action.

## Operator components and coefficients

`mainOp` compresses the integrated operator of $f_p$ composed with $U$ to the closed span of the main selection. `piDisc` pairs this with each proper compression. The main term has weight one. `trace_piDisc` identifies the rest of the trace with `ProperTerms.remainder`, using $w(M)^{-1}|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1}$ for every proper regular class. See `ProperLevi.Weight` for the orbit convention and `notes/trace-formula/twisted-spectral-estimates.md` for the comparison with p. 1205.

With Lebesgue measure in the inner product coordinates of $A$, `coefficient` is
$$I_\nu(c^V,X,f)=\int_A e^{-\lambda_p(X)}\operatorname{tr}\pi_{\mathrm{disc},\nu,\lambda_p}(c^V)(f)\,dp.$$
Thus the dual measure in $\lambda=i\ell$ coordinates is the pushforward of $dp$. `coefficient_zero` removes the external phase at zero. Given `IntegrableTraces`, `coefficient_zero_split` applies the finite weighted integration formula to the proper classes and adds the main integral. `integrable_coefficient` bounds the integrand for arbitrary $X$ by the same integrable absolute trace. `atRadius` takes the unordered sum of the zero coefficients over a specified set of labels with specified radius function equal to $t$.

These definitions use the total trace, integral and infinite sum operations. `Operators.Traceable` and `IntegrableTraces` make the corresponding analytic conditions explicit. The module does not establish those conditions for a test class, summability over labels, the classification of admissible labels, or the realization of the radius as $\|\operatorname{Im}\nu\|$. The construction of the automorphic twist and of all proper terms, their compatibility with the outside normalization, and identification of the Fourier integral with a slice of the adelic test require additional results.
