# The normalized principal series of adelic SL₂

In `Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper`, fix a
number field \(F\), test compacts with a maximal compact at infinity,
a unitary Hecke character \(\chi\), and a real twist parameter \(x\).
Write \(G=\mathrm{SL}_2(\mathbb A_F)\) and let \(M\) be the diagonal
torus. Use the upper Iwasawa chart `testChart` with probability Haar
on its compact subgroup \(K\) and the radical measure `unipotentMeasure`
of `OutsideSplitConstantTerm`.

For \(m=\operatorname{diag}(a,a^{-1})\), `principalWeight` is
\[
  |a|_{\mathbb A_F}\,(\operatorname{twist}(\chi,x))(a).
\]
Multiplicativity follows from `density_eq` and the character laws.
The norm squared is the upper modulus by `density_eq_sqrt` and
unitarity of the twisted character. The upper radical is commutative
by the additive homeomorphism `radicalCoordinate`, so its left Haar
measure is right invariant. The result `adelicHaarUnimodularity`
supplies the right invariance of Haar on \(G\) and \(M\). Thus
`norm_rightShift` applies and gives `principal_shift`.

`principalSpace` is the closure in \(L^2(K)\) of restrictions of
continuous sections transforming on the left by this weight on \(M\)
and trivially on the upper radical. The right translation representation
`principal` is the specialization of `InducingKernel.induced` using
`principal_shift`. It preserves norms and has continuous orbits.

For an ordinary test \(f\), `principalOp_apply` expresses the action as
the strong integral of \(f(g)\operatorname{principal}(g)\) against
ambient Haar. The test has finite-dimensional left compact translates
by `leftFinite_ordinary`. Applying `integrated_trace` with `iwasawa`
proves trace class and equality of its trace with the full kernel trace
in `principalOp_trace`. The computation `normalizedOp_trace` then gives
`principalOp_character`, the integral of the ordinary constant term
against the twisted character on \(M\).
