# Central averaging of the unrestricted radius expansion

Arthur, *A stable trace formula I. General expansions and asymptotic
formulae*, §3, pp. 46–49, starts the proof of Proposition 3.3 by applying
the unrestricted spectral formula to central translates of a lift. The
selection in the resulting central integral gives (3.14). The splitting of
the global operator and invariant descent then lead to (3.13).

## Selection for all inducing groups

For an ambient Levi $N$, `InductionSystem` has a `CentralInduction` for
every $M\le N$ with the parameter space of the relative twists. Write
$g$ for the norm-one lift of $f\times u^V$ taken by the level. `series`
evaluates the unrestricted integrated trace series, and `atLevel`
restricts the action to the image of the linear lift on the labels
with prescribed central character. This restriction preserves the
trace-class property. `selected` sums the resulting traces with the
discrete coefficient and the measure of the relative axis. Each series
is extended by zero outside the Levi interval.

Assume summability over the unrestricted labels of the integrated
contributions at $g$ for each $M\le N$. By `CentralInduction.project`,
`average` proves integrability of the quotient integrand
$z\mapsto\mathrm{series}_M(g_z)\zeta(z)$ and identifies its integral
with `selected`. `InductionSystem.project` substitutes the unrestricted
expansion of the cuspidal radius sum at each $g_z$ into `GlobalInput.JAt`.
It moves the finite Weyl-weighted sum of these integrable functions
through the integral. This proves the projected operator formula on the
chosen lifts.

## Comparison with the local splitting

`selected_eq` compares these operators with those of an
`IntertwiningComparison`. For each selected label the two weights and
the actions at the given test must correspond under a unitary isomorphism
almost everywhere on the relative axis. Invariance of the operator trace
under unitary conjugation identifies the integrands almost everywhere,
which suffices for equality of the integrals and hence of the series.

`RadiusComparison` collects these hypotheses and both operator models.
Its `project` gives (3.14) in the models used for splitting.
`RadiusComparison.expansion` applies `IntertwiningComparison.invariant`
and `absolute` with such data on all Levi subgroups and tests. This gives
(3.13) and integrability of the product of the absolute values on each
Levi at the fixed radius. The unrestricted spectral formula, the
summability on lifts, the inducing systems, and the hypotheses for
comparison and splitting remain inputs. The result makes no assertion
of joint absolute convergence over the radii and representation spaces.
