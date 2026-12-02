# Proof of the abstract simple trace formula weighted by a character

`Langlands.TraceFormula.abstractSimpleWeightedTraceFormula.{uG}` proves
`Langlands.TraceFormula.AbstractSimpleWeightedTraceFormulaStatement.{uG}`. It gives the trace of
`R(f) ∘ M_ω` on `L²(Γ \ G, ν)` as the finite sum of the supplied centralizer quotient volumes
times the weighted orbital integrals. A class whose centralizer carries a nontrivial value of `ω`
contributes zero. The hypotheses and measure conventions are given in the
[statement](AbstractSimpleWeightedStatement.md).

## Kernel and diagonal trace

The identity automorphism of `G` induces the identity on `Γ \ G`, and its `twistOperator` is the
identity on `L²`. Thus `twistedKernelOperator_ae_eq` identifies `R(f)` with the integral operator
of kernel `K(Γ x, Γ y) = ∑_{γ ∈ Γ} f(x⁻¹ γ y)`. Applying it to `M φ` and using the supplied
almost-everywhere formula for `M φ` gives the kernel
\(W(q,q') = K(q,q')\omega_\Gamma(q')\) for the composition. The quotient map proves continuity
of `ωΓ` from its pullback `ω`. Consequently `W` is continuous, and each row has the same
pointwise norm as the corresponding row of `K`. The rows of `K` are in `L²` by
`memLp_twistedQuotientKernel_row`.

The trace-class hypothesis implies that the weighted operator is Hilbert–Schmidt. The theorem
`memLp_uncurry_of_isHilbertSchmidt` then puts `W` in `L²(ν × ν)`. Applying
`traceClassContinuousKernelDiagonal` to `W` gives the trace as
\(\int_{\Gamma\backslash G} K(q,q)\omega_\Gamma(q)\,d\nu(q)\).

## Unfolding the diagonal

For each representative \(\delta=r_i\), write \(H=C_\delta\) and \(L=\Gamma\cap H\). Choose a
continuous nonnegative normalizing function \(\rho\) for \(L\) with the counting measure, so
\(\sum_{\ell\in L}\rho(\ell x)=1\) for every \(x\). The function used to unfold this class is

\[
F_\delta(x)=\rho(x)\,\omega(x) f(x^{-1}\delta x).
\]

Put \(v=\nu_{\Gamma H}((\Gamma\cap H)\backslash H)\). The theorem
`IsCompatible.isNormalizingFunction_div_measure_univ` makes \(\rho/v\) a normalizing function
for \(H\) with its supplied measure. The given absolute integrability of the unweighted
orbital function on \(H\backslash G\) therefore gives integrability on \(G\) after multiplication
by \(\rho/v\), using `IsCompatible.integrable_descend_iff`. Scaling by the finite positive \(v\)
and using \(|\omega|=1\) gives integrability of \(F_\delta\). This is how the proof controls the
class integrals. It uses the given integrability and finite volumes directly, so the additional
support condition modulo \(\Gamma\) is redundant for this argument.

The proof applies Weil integration for integrable complex functions by composing the Library's
`orbitKernel` with the compatible quotient measure. This gives both integrability of almost every
row and integrability of the quotient average. Averaging \(F_\delta\) over the counting measure
on \(\Gamma\) gives the weighted class sum at almost every \(\Gamma x\). Indeed, for a conjugate
\(c=d^{-1}\delta d\), the conjugating elements are exactly \(\ell d\) for \(\ell\in L\). They
give the same conjugate \(x^{-1}cx\) and the same character value \(\omega(x)\), because
\(\omega|_\Gamma=1\). Their coefficients sum to \(\sum_{\ell\in L}\rho(\ell d x)=1\).
The absolute summability of the counting-measure rows justifies grouping by these fibres.

At each \(x\), `hasFiniteSupport_twistedKernel_terms` gives finite support for the diagonal
sum over \(\Gamma\). Distinctness and coverage of the representatives identify the finite sum
of the class sums with the weighted diagonal. Weil integration over \(\Gamma\backslash G\)
therefore writes its integral as \(\sum_i\int_G F_{r_i}\,d\mu_G\).

## Integration over the centralizer

Apply Weil integration to \(F_\delta\) over \(H\backslash G\), and then to its \(H\)-row over
\((\Gamma\cap H)\backslash H\). At the representative \(c\in H\) of an inner coset the sum
over \(\ell\in L\) collapses by \(\sum_\ell \rho(\ell c x)=1\). The factors of the row that
survive this sum are \(\omega(c)\omega(x)f(x^{-1}\delta x)\), since \(c\) and \(\ell\) commute
with \(\delta\) and \(\omega(\ell)=1\). Thus the outer integrand at \(Hx\) is

\[
\omega(x)f(x^{-1}\delta x)\,J,\qquad
J=\int_{(\Gamma\cap H)\backslash H}\omega(c)\,d\nu_{\Gamma H}(c).
\]

If \(\omega|_H=1\), then \(J=v\). The remaining integrand is exactly
`weightedOrbitFunction`, and its integral is `weightedOrbitalIntegral`. For any \(a\in H\),
right translation preserves \(\nu_{\Gamma H}\) and multiplies the descended character by
\(\omega(a)\), so \(J\omega(a)=J\). When \(\omega(a)\ne1\) this gives \(J=0\) and the outer
integral is zero. This argument uses the quotient as a space of left cosets, with right
translation by \(H\).

## Source locators

- Getz–Hahn, *An Introduction to Automorphic Representations, with a View Toward Trace
  Formulae* (2024). The relative trace and orbital integral are (18.8)–(18.11), printed
  pp. 477–478 (PDF pp. 484–485). Theorem 18.2.5 is on printed p. 479 (PDF p. 486), and the
  geometric calculation is (18.19)–(18.21), printed pp. 481–482 (PDF pp. 488–489).
  Taking the acting subgroup to be diagonal and its character to be \(\omega^{-1}\) gives
  the weight and stabilizer conventions above. Lemma 17.8.5, printed p. 466 (PDF p. 474),
  gives the volume and vanishing alternatives for the stabilizer character integral.
  Literature ID `getz-hahn-2024-automorphic-representations`, SHA-256
  `a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
- Henniart–Herb, *Automorphic induction for GL(n) (over local non-Archimedean fields)*,
  Duke Math. J. 78 (1995), Lemma 7.3, printed pp. 163–165 (PDF pp. 33–35). The proof on
  printed p. 164 uses the kernel weighted in its second variable, and the change of
  variable on p. 165 gives vanishing for a nontrivial character on the centralizer. Here
  the abstract hypotheses give the relevant integrability and compatible quotient
  measures directly. Literature ID `henniart-herb-1995-induction`, SHA-256
  `5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.
- Brislawn, *Traceable integral kernels on countably generated measure spaces*,
  Pacific J. Math. 150 (1991), Corollary 3.2, printed p. 237 (PDF p. 10), identifies the
  trace with the diagonal integral for a kernel continuous at almost every diagonal point.
  The integrability of the diagonal follows from Theorems 2.4 and 3.1, printed pp. 234–235
  (PDF pp. 7–8). Literature ID `brislawn-1991-traceable-integral-kernels`, SHA-256
  `c985964e1923282f40564248ecf6e7ae01ddfb165cc3cd8460031f9bcdc0df12`.
