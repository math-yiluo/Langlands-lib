# Right translation in the compact picture

Work in `Langlands.TraceFormula.Ordinary.OutsideRatios.InducingKernel`.
Let \(I\) be an Iwasawa chart with compact subgroup \(K\), let \(dk\)
be a finite measure on \(K\), and take a continuous scalar weight \(w\)
on the Levi. The space `picture I w dk` of `OutsideKernelPicture` is
the closure in \(L^2(K,dk)\) of restrictions of continuous functions
with the covariance
\[
  \varphi(i(m)uy)=w(m)\varphi(y).
\]

The representation `induced` uses the norm identity
\[
  \|k\mapsto\varphi(kg)\|_2=\|k\mapsto\varphi(k)\|_2
\]
for every such function and every \(g\). This is the hypothesis `hn`.
For the normalized weight with \(\|w(m)\|^2=\delta(m)\), the identity
is `norm_rightShift` of `OutsideKernelNorm` under its Haar measure
and unimodularity assumptions.

The construction is a consequence of this identity and the closure
description of the space. Right translation `shift` preserves covariance.
The map `embedSection` taking a section to its restriction class has
dense range by the subtype closure formula. The norm identity lets
`LinearMap.extendOfIsometry` extend the map taking a restriction class
to the translated restriction class, including when restriction has
a kernel. The identity and product laws hold on the dense image by
the group laws in \(G\), hence everywhere by continuity. This gives
`induced_embed` and `norm_induced`. Each operator is onto since the
action of the inverse supplies an inverse.

For `continuous_induced`, joint continuity of \((g,k)\mapsto\varphi(kg)\)
first gives continuity of the orbit into \(C(K,\mathbb C)\), hence into
\(L^2\) by the continuous linear map `ContinuousMap.toLp`. An arbitrary
vector is within \(\varepsilon/3\) of a restricted section. Every
translate is within the same distance of the corresponding translated
section by isometry. The triangle inequality now gives continuity of
the orbit of the original vector.
