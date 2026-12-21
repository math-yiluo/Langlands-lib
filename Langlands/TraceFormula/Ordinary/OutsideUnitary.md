# Scalar estimates for unitary meromorphic ratios

J. Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§3, pp. 42–45, uses estimates for local and global normalizing factors
in the proof of Lemma 3.2. This module derives scalar sufficient conditions
for the estimates of `OutsideRankOne` using real meromorphic functions on
the unitary axis. The scalar functions and their hypotheses must be
supplied by the application.

## Removal of singularities

For $f:\mathbb R\to\mathbb C$ meromorphic, `phase f` is its meromorphic
normal form. If $|f|=1$ on a dense set, the same holds at every point of
continuity, hence in a punctured neighborhood of each point by local
analyticity away from isolated exceptional points. Negative order would
force the modulus to tend to infinity. Thus the normal form is analytic,
and the punctured limit shows it has modulus one everywhere
(`analytic_phase`). The same limit gives agreement with $f$ wherever it
is continuous, and translation of punctured neighborhoods shows that all
periods of $f$ are preserved.

## Local and fixed-parabolic terms

Write $s^+,s^-$ for one pair of factors, expressed in the same real
coordinate $t$. On a regular domain the chain rule for the half shifts
and the quotient rule give

$$
  \operatorname{localSlope}(s)=\tfrac12\frac{(s^-/s^+)'}{s^-/s^+}.
$$

Suppose the quotient is meromorphic and periodic with a nonzero period,
and the factors have equal modulus on an open dense regular domain. Then
`localSlope_periodic` supplies a real analytic extension with weighted
integrable norm. Indeed the normal form of the quotient is a nonvanishing
analytic periodic function, as is needed to take its logarithmic derivative.
The latter is continuous and periodic, so its range is bounded. The
argument allows common singularities of the individual factors.

For the fixed-parabolic full shift `fixedSlope_eq` gives $-(s^+)'/s^+$.
Suppose $s^+$ is meromorphic with modulus one on an open dense regular
domain. The norm of the continued logarithmic derivative equals the norm
of the derivative of the normal form. Thus `fixedSlope_unitary` uses only
`WeightedVariation`, the integrability of this last norm against
$(1+|t|)^{-N}\,dt$ for some natural number $N$, in addition to the
regularity and unitarity assumptions. This module does not prove that
variation bound for global normalizing factors.
