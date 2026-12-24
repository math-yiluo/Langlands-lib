# The proper normalized trace at a height frequency

Let \(s\) be a spectral label at level \((L,V)\), \(k\) a compactly supported
continuous test on the norm-one group, and \(b\) a Schwartz height profile
with \(b(0)=1\). Use `HeightProfile.extend` to form the adelic test and
`ordinaryDatum.fibreHaar` for its norm-one slice. Assume the translate
estimates on the classes with this label.

`AtZero.heightProper_trace` proves that for every proper pair \(i\) and
every frequency \(p\), the corresponding compression in
`NormalizedDiscrete.piDisc` is trace class with trace
\[
  \widehat b(p)\,\operatorname{tr}_{T_i}(s,dn,k),
\]
where \(T_i\) is the ordinary proper term. Indeed `HeightProfile.compression`
expresses the compressed operator as a scalar times the compression on the
zero slice. `AtZero.heightProper_of_traceClass` needs only trace class
for that index on the norm-one group. It uses
`AtZero.labelSlice_proper_traceClass_iff` and `AtZero.labelSlice_proper_trace`
to transfer trace class and compute the trace on the zero slice. Scalar
multiplication of trace-class operators gives the formula. The translate
estimates supply this hypothesis in `AtZero.heightProper_trace`.

`AtZero.properFrequency` sums the traces of the proper compressions with
their Weyl and determinant weights. For the rational GL₂ data of
`MeasuredGLTwo`, under `GLTwoFamilyStatement`, `LeviHeightActionStatement`
and `GLTwoCoefficientStatement`, `MeasuredGLTwo.properFrequency_eq` uses
`MeasuredGLTwo.proper_sum` to reduce this sum to
\[
  \tfrac14\widehat b(p)\,\operatorname{tr}_{T_w}(s,dn,k)
\]
for the exchange index \(w\). `MeasuredGLTwo.integral_properFrequency` proves
integrability and computes its integral as
\(\tfrac14\operatorname{tr}_{T_w}(s,dn,k)\). The Fourier transform is
Schwartz and has integral one by `HeightProfile.integral_fourier`. Thus the
proper contribution at height zero is independent of the chosen profile.
