# Absolute convergence across labels and frequencies

Fix an ordinary proper index \(i\) with finite profiles at radius \(t\).
`DiscreteData.properBlockTrace` is the trace of the corresponding
unweighted block of `NormalizedDiscrete.piDisc` on a height extension.
The label runs over the actual label fibre at \(t\).

For a norm-one test and any central translate \(k\) of it,
`properBlockTrace_spec` proves the factorization
\[
 u(a,p)=\widehat b(p)\,r(a),
\]
where \(r(a)\) is the trace of the norm-one term at label \(a\) with the
fibre Haar measure. It also proves `NormalizedDiscrete.AbsoluteTraces`.
Thus each frequency function is integrable and
\(\sum_a\int |u(a,p)|\,dp\) converges.

The proof uses the singleton trace family for \(i\). Finite profiles give
the translate estimate, which passes to the central translate and each
label. `AtZero.heightProper_of_traceClass` now gives the factorization.
The disjoint slice expansion gives summability of \(r\), and the integral
of \(|u(a,p)|\) equals \(\|\widehat b\|_1 |r(a)|\).

For the rational GL₂ data, with the family, height action and coefficient
statements, a Cartan frame and the standard infinite compact,
`MeasuredGLTwo.absolute_exchange` uses the proved finite profiles of the
exchange. `absolute_properFrequency` includes its weight \(1/4\).
`integral_tsum_properFrequency` proves integrability of the pointwise
label sum and identifies its integral with `normalizedExchangeRadius`.
The common Fourier factor can be taken outside the sum, so this argument
needs no countability hypothesis on the type of labels.
