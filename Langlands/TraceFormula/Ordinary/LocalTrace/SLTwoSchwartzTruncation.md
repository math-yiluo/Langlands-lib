# The preliminary constant term on Cartan Schwartz pairs

For $G=\mathrm{SL}_2(F)$ and `Uniformizer.GroupSchwartz` as in
`SLTwoCartanSchwartz`, take group Haar measure $dg$, diagonal Haar
measure $dt$ normalized on the units, and the compatible Weil quotient
measure $dq$. Use the image of $dg$ on $G/Z(G)$ for both central
quotient integrations. Write $e$ for `ellipticTerm`, $b$ for
`splitDensity` including the absolute discriminant, and $v$ for the
orbital volume at lattice scale `π.step`.

`schwartzConstant` is `integratedConstant` on these pairs, namely

$$
e+\tfrac12\left(\int b-\int b v\right),
$$

with split integration over $dt\times dq\times dq$.
`continuous_schwartzConstant` proves joint continuity by
`SLTwoSchwartzDensity` and Fubini on the elliptic term.
`schwartz_hasConstantTerm` proves that this is a constant coefficient
for the actual central kernel truncation along every regular region
with positive parameter. This is an existence statement, including
when the filter is trivial.

The proof follows the decomposition of `SLTwoAsymptotic`. For each
lattice cutoff the group integral of `SLTwoSchwartzKernel` is absolutely
convergent. Apply `weylIntegral` to the integrated conjugacy function
and `splitTruncation_eq_weyl` on the split locus. The elliptic term
converges by `ellipticTruncation_tendsto`. The two split integrability
bounds allow `orbitalCutoff_hasConstantTerm` to handle the finite
cutoff integrals and their affine asymptotic together. Add the two
asymptotics with the relative Weyl factor and restrict the filter.

With uniqueness on the lattice at parameter one, `geometricExpansion`
identifies `localDistribution` with `geometricSide` for
$0<\delta\le 2$. The filters agree in this range, and
`integral_splitDensity_sub` identifies the difference of the split
integrals with the integral of the lattice-weighted orbital term.
This formula retains the unweighted split summand.
