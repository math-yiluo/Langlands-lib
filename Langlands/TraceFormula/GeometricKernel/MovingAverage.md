# Central averages along twisted orbits

Write \(Z\) for the canonical positive split centre and \(U=Z^\theta\).
For the measures in `CentreMeasures`, `fixedAverage` integrates
\(u\mapsto f(ug)\) over \(U\). The `movingAverage` at \([z]\in U\backslash Z\)
is this same average at \(\theta(z)z^{-1}g\). This argument comes from
`twistedConj_centre` since replacing \(x\) by \(zx\) in
\(g=x^{-1}d\theta(x)\) multiplies \(g\) by \(\theta(z)z^{-1}\).

For a continuous compactly supported complex function on the adelic
group and a twist satisfying `SplitRegular`, `integral_movingAverage`
proves absolute convergence and the formula
\[
  \int_{U\backslash Z}\int_U f(u\theta(z)z^{-1}g)\,du\,d[z]
    = j^{-1}\int_Z f(zg)\,dz ,
\]
where \(j\) is `jacobian θ`. The proof takes the quotient average of
the compactly supported function \(z\mapsto f(zg)\) and composes it
with `movingShift`. The pushforward formula in `MovingCentre` supplies
the factor \(j^{-1}\), and compatibility of the quotient measure gives
the integral over \(Z\).

`measurable_fixedAverage` gives measurability in \(g\) for continuous
\(f\). For compactly supported \(f\) under the same regularity assumption,
`integral_norm_movingAverage_le` bounds the integral of the norm of the
inner average by \(j^{-1}\left|\int_Z |f(zg)|\,dz\right|\).
It applies the triangle inequality inside each fibre and the formula
above to the complex-valued function with real value \(|f|\).
