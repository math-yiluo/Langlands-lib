# Projected radius expansion on induced sections

This construction implements the comparison in Arthur, *A stable trace
formula I*, §3, pp. 47–49, under hypotheses on the inducing spaces,
chamber operators, branch actions and estimates.

Fix a radius, an ambient Levi $N$, a level test $f$ and a
`ChamberFactorization`. The `original` section family uses the weight
induced by the unnormalized chamber operators on the spherical labels
selected by the central character. All other weights are unchanged.
The `extended` family uses the sum of the normalized weights multiplied
by the outside coefficients on these labels. Chamber descent gives
agreement on the outside fixed subspace. This suffices for equality of
the traces on the lift of $f$, since its integrated action takes values
in that subspace. Central translation by $z$ multiplies both traces by
the inverse of the inducing central character evaluated at $z$.

`Estimates` specifies the height models and measures, the identification
of Levi intervals, a compact picture, derivative bounds with finite
support or summable costs, branch compressions, countability, regularity
and measurability. `Estimates.comparison` uses the compact picture to
annihilate ramified terms, the extended weight to split the operator,
and `BranchCompression.integral` to evaluate the relative integral.

For `X : D.FullAxes H W`, `X.chart K` sends `W.dξ K` to Euclidean
volume on `D.a K ⊓ X.zᗮ`. Separately, `D.NormalizedAxes` requires
`D.parameter h` to send `P.axis h` to Euclidean volume on
`D.a M ⊓ (D.a K)ᗮ` for every $h:M\le K$. For $k:K\le N$ with $K<N$,
orthogonal addition `X.join k` thus sends `P.axis k × W.dξ N` to
`W.dξ K` with unit Jacobian. On almost every relative fibre the
scalar $b$ in the compression is separately required to integrate to
one against `W.dξ N`. For $K=N$ the relative axis is a singleton of
mass one and the ordinary compression uses $b=1$.

`original_integrable` and `original_absolute` carry the absolute estimates
of `ProjectedBounds` back to the original global traces in (3.14).
`Complement` requires summability of the integrated contributions at the
lift on the excluded central characters. The bijection `CentralRestriction.selected`
identifies the other part with the selected series. Combining these two
parts gives summability of the unrestricted contributions.

Given the norm-one radius formula at the central translates of the lift,
`projected` proves (3.14) on the original spaces by central averaging.
It multiplies the translated formula by $\zeta(z)$ and integrates
against the right-invariant probability measure on the quotient of
the kernel of the central heights by the rational central subgroup
$\Gamma$. Character orthogonality kills the nonmatching characters
and gives the selected character coefficient one.
`radius` transports the same formula and summability to the extended
family and constructs a `RadiusComparison`. Its comparison gives the
weighted expansion in (3.15). With such inputs for every ambient Levi
and test, `RadiusComparison.expansion` gives the invariant formula and
absolute integrability at the fixed radius. The construction does not
establish the analytic inputs for general induced representations.
