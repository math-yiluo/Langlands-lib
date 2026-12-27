# Compact reduction for the flag weight

Fix the truncation parameter and a compact set \(\Omega\) in the adelic
group. `Adelic.FlagReduction` gives a compact region and a finite set of
rational elements. Its reduction property concerns pairs \((x,d)\) with
\(x\) norm one, \(d\) rational, nonzero flag weight and
\(z x^{-1}d\theta(x)\in\Omega\) for some split central \(z\). One
rational \(a\) puts \(a^{-1}x\) in the region and simultaneously puts
\(a^{-1}d\theta(a)\) in the finite set.

`exists_flagReduction` obtains such data in a deep chamber independent
of \(\Omega\). This is an internal consequence of the relative kernel
support bound, which permits arbitrary subsets of the rational elements
as masks and only needs a support condition on the function.

* Use the indicator of a relatively compact open neighborhood of
  \(\Omega\). Its split central average at \(g\) is nonzero whenever
  some \(zg\) belongs to \(\Omega\). The preimage of the open set in
  the split center is then open and nonempty, and it is contained in a
  compact set. Thus its Haar measure is positive and finite.
* Apply `familyExpansion` to the incidence family at \((x,d)\). For a
  nonzero weight there is a nonzero relative term. Its parabolic
  invariance allows a representative \(t x\) in the truncated Siegel
  set. In the rational relative kernel at this point, use the singleton
  mask \(\{t d\theta(t)^{-1}\}\), the indicator test and the trivial
  character. Each parabolic sum reduces to the incidence factor times
  the same central average at \(x^{-1}d\theta(x)\). Hence the rational
  relative kernel is nonzero.
* `rationalRelativeKernel_compact` now confines \(t x\) to one compact
  region. `centralAverageStatement` bounds the possible rational
  elements \(t d\theta(t)^{-1}\) there by a finite set. Take
  \(a=t^{-1}\).
