# Absolute unfolding for a regular class at arbitrary depth

Fix a regular rational point $d$ for the twist $\theta$. Let $H$ denote the
norm-one adelic group, $Z$ the canonical split centre and $\Lambda$ the
rational twisted stabilizer of $d$. For a test region $\Omega$, the set
`regularFlagRegion` consists of the cosets $\Lambda x$ for which the signed
flag weight at $x$ is nonzero and $z x^{-1}d\theta(x)\in\Omega$ for some
$z\in Z$. The definition uses the chosen quotient representative. Under the
transport hypothesis the weight is invariant under $\Lambda$.

For compact $\Omega$, `regularFlagRegion_cover` gives a compact set of lifts
in $H$ at each truncation parameter. The proof derives this extension of
`FlagReduction.compact_cover` from `flagWeight_recover`. For a difference
of weights we take the union of two compact sets of lifts. Translating the
argument by $t$ in the norm-one twisted centralizer preserves the twisted
conjugate and translates a set of lifts by $t^{-1}$, since $t$ commutes
with $\Lambda$. Deep in the chamber, rational invariance lets us apply the
known cover to an arbitrary representative. These facts give the hypotheses
of the recovery theorem.

For continuous compactly supported tests and continuous unitary characters
trivial on rational points, `integrable_regularFlagSummand` uses the cover,
local bounds on the flag weight and continuity of the centrally averaged
orbital factor. The descended product is measurable, bounded and compactly
supported. In `unfold_regularFlag` the union of rational translates of a
fundamental domain for the rational points gives a fundamental domain for
$\Lambda$. Unfolding the sum of norms gives a finite integral. Unfolding
the complex sum gives `regularFlag` with counting measure on $\Lambda$.
Absolute values are taken **after** the signed flag sum for each conjugate.

Assume also that the character is trivial on $Z$.
`rationalIntegral_regular_all` transfers this calculation to the canonical
quotient by the measure-preserving norm-one identification. For tests in
`tests F G`, `integrated_regularFlag_all` identifies the flag integral with
the integrated geometric contribution by `flagIntegral_eq_orbital` and
`integrated_regularFlagOrbital_all`, using `regularOrbitalMeasures` for
existence of compatible measures. Hence `integrated_regular_all` gives
absolute integrability of both diagonals and vanishing of the integral of
their difference at every parameter.
