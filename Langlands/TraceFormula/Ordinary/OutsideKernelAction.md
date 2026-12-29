# Integrated translation in the scalar compact picture

Use the chart and kernel $B_w$ of `OutsideKernel` with $dk$ finite.
`InducingKernel.operator` is the continuous linear operator on the full
$L^2(K,dk)$ with this kernel, obtained from `continuousKernelProfile`
by taking the $L^2$ class of the continuous output. Its integral formula
holds almost everywhere by `operator_apply`.

For a continuous function $\varphi$ on $G$, `Covariant` requires
$\varphi(i(m)ug)=w(m)\varphi(g)$. If $dg$ is left invariant and the
pushforward of $dm\,du\,dk$ by the Iwasawa map, `integral_section` gives

$$
\int_K B_w(k,l)\varphi(l)\,dl
=\int_G f(g)\varphi(kg)\,dg.
$$

The proof translates by $k^{-1}$ on the right side, uses the pushforward,
then applies covariance and Fubini. The common compact support bound in
`support_box` gives integrability. Thus `operator_section` identifies the
operator on restrictions of these sections with integrated right translation.

For $w=\delta\chi$, `trace` proves that if the operator on the full
$L^2(K,dk)$ is trace class then its trace is
$\int_M f_\delta(m)\chi(m)\,dm$. Indeed `traceClassContinuousKernelDiagonal`
applies to the continuous kernel on the compact group, and
`InducingKernel.diagonal` evaluates its diagonal integral. This derives
the scalar compact picture calculation for the induced characters in
Arthur, *A stable trace formula I*, §3. The result concerns this specific
operator and does not assert equivalence with any other realization of
parabolic induction.
