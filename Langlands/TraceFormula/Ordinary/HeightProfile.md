# Normalized height profiles and separated tests

A `HeightProfile` is a Schwartz function \(b\) of the real height with
\(b(0)=1\). `bump` gives a compactly supported example. Fourier inversion
at zero gives \(\int \widehat b(p)\,dp=1\) with the volume and transform
used by `NormalizedDiscrete`.

For a normalized datum `B`, a height slice `S` and a test \(f\), write
\(F(g,x)\) for `B.splitTest f (g,x)`. The condition `b.Separates S f` means
that for almost every \(g\) in the slice measure and every height \(x\),

\[
 F(g,x)=F(g,0)b(x).
\]

`transform` computes the partial Fourier transform by `heightFourier_mul`.
If the restriction at zero is integrable, `regular` proves `S.FourierRegular f`
by integrability of the resulting product and continuity of \(b\) at zero.

Assume the full test is integrable and Fourier regular. For an isometric
representation with measurable orbits acting trivially on the lifted
heights, `operator` combines `Slice.integrated_eq` with the product formula.
The operator at frequency \(p\) is \(\widehat b(p)\) times the operator of
the zero slice. This identity persists after right composition by a fixed
bounded operator and compression to any closed subspace. If the resulting
zero-slice compression is trace class, `compression_trace` gives trace class
at every frequency, integrability of its trace and the integral equal to the
zero-slice trace. This is the separated-test calculation of
`ProperLevi.tensorFourierInput` applied in split coordinates, allowing
almost-everywhere factorization and working directly with operator scaling.

`HeightProfile.coefficient_zero` applies the calculation to the main and
proper selections for one label. It assumes preservation of the canonical
subgroup by the twist, triviality of the proper actions on lifted heights,
and trace class of the selected zero slice. It proves trace class of
`piDisc` at every frequency, `IntegrableTraces`, and equality of the
coefficient at height zero with the weighted trace of `sliceDisc`.
`coefficient_zero_split` supplies the finite weighted sum with the original
Weyl coefficients. The proof requires no additional frequency estimates.
