# Fourier inversion for one ordinary spectral label

Fix standard terms `R : AtZero C`, a spectral label \(s\), levels \(L\) and a
finite set \(V\) of places. For a choice of real height coordinates \(e\),
`R.labelCoefficient L V s e hf` evaluates the normalized Fourier coefficient
of the integrable adelic test \(f\) at height zero. The datum is untwisted and
the proper operators come from `R.full Measure.haar`.

Put \(S=\mathrm{labelClasses}(D.hG,L,V,s)\), and let \(dn\) be `fibreHaar`
from the disintegration for \(e\). Suppose the ordinary slice has
`FourierRegular f` and \(f(n)=k(n)\) for \(dn\)-almost every norm-one point,
where \(k\) is continuous and compactly supported. Assume the translate
estimates `Estimated` on \(S\) for \(k\,dn\), and `FrequencyEstimate` for the
normalized main component and each proper component of the adelic family.
Then `AtZero.coefficient_zero_eq_trace` proves integrability of the individual
traces in the frequency variable and identifies the zero coefficient with

\[
  \operatorname{tr}_{S}(T_G(k)) +
  \sum_{i=(l,w)} c_l(w)\operatorname{tr}_{S}(T_i(k)),
\]

the trace of `R.family D.hG` on \(S\) with measure \(dn\). The sum uses the
finite index of regular classes and the coefficient of `levi l` evaluated at
\(w\). `AtZero.labelCoefficient_eq_trace` gives the equality alone.

The proof first treats a family of proper operators whose component trace
values and trace-class properties on the zero fibre are known. Applying
`NormalizedDiscrete.coefficient_zero_eq_slice` gives integrability and the
trace of the slice. Expanding that trace replaces the main and proper
components by the specified values with the original weights. For `R.full`,
the split centre acts trivially by `full_lift`. The component results of
`LabelSliceTrace` supply exactly those values and trace-class properties.
Finally `AtZero.trace` expresses their weighted sum as the ordinary family
trace. This comparison concerns one label and retains both sets of analytic
estimates as hypotheses.
