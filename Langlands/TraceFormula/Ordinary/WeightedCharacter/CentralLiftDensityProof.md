# Proof of compact lifting and density

`Langlands.TraceFormula.Ordinary.WeightedCharacter.centralLiftDensity`
proves `CentralLiftDensityStatement`. The lifting assertion is the private
lemma `exists_project_eq` of this file; the density assertion follows from it.

## Compact lifting

Let \(f:G\to\mathbb C\) be continuous, satisfy \(f(zx)=\zeta(z)^{-1}f(x)\),
and choose a compact \(K\) with \(\operatorname{tsupp}(f)\subseteq ZK\).
Its image under the continuous projection \(q:G\to Z\backslash G\) is
compact. Apply `Langlands.QuotientIntegration.realQuotientCompactNormalization`
to \(q(K)\), obtaining a nonnegative real \(b\in C_c(G,\mathbb R)\) with
\(\int_Z b(zx)\,dz=1\) whenever \(q(x)\in q(K)\).
Set \(F(x)=b(x)f(x)\); it is continuous, and its support is controlled by
that of \(b\), so \(F\in C_c(G,\mathbb C)\).
Equivariance and the nonvanishing of the circle character give
\[
  F(zx)\zeta(z)=b(zx) f(x).
\]
Pulling the constant \(f(x)\) out of the integral and commuting the real
inclusion with integration gives
\(P_\zeta F(x)=\bigl(\int_Z b(zx)\,dz\bigr)f(x)\).
For \(f(x)=0\) this is \(0=f(x)\). Otherwise \(x\) lies in the support of
\(f\), hence \(x=zy\) with \(z\in Z\) and \(y\in K\), so \(q(x)=q(y)\in q(K)\)
and the normalization gives \(P_\zeta F(x)=f(x)\).

## Density

`Langlands.TraceFormula.Ordinary.NonarchimedeanHecke.denseRange_toCentralSchwartz`,
applied to the hypotheses of the second assertion, shows that the inclusion
of the nonarchimedean Hecke space into `CentralSchwartz Ξ σ Z ω.toMonoidHom`
has dense range. Every function in this range is locally constant, hence
continuous, is equivariant for \(\omega\), and has compact support modulo
\(Z\) by
`Langlands.TraceFormula.Ordinary.CentralCharacterTestSupport.hasCompactSupportModulo`.
The lifting assertion therefore gives each such function a compact lift, so
the range lies in the set of tests admitting compact lifts, and that set is
dense by `Dense.mono`.
