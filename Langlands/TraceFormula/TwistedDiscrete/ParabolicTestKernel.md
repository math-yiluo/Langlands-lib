# Discrete Levi operator kernel for a parabolic

Let $X$ be an `InducingParabolic`, with unipotent radical $N$, Levi $M$ and compact subgroup $K$. Write $j$ for the Levi inclusion into the ambient group and $l$ for its inclusion into the parabolic. Write $e_\eta$ for `parameterPower` and $\rho_P$ for `halfModulusParameter`. For a compact smooth test $f$, `parabolicKernelEntry` sends a vector $v$ of the canonical discrete spectrum of $M$ to the following vector in its ambient quotient $L^2$.

$$
\int_{N(\mathbb A)}\int_{M(\mathbb A)}
 e_{\lambda-\rho_P}(l(m))\,f(k^{-1}u j(m) k')\,\pi_0(m)v\,d\mu_M(m)\,dn(u).
$$

Here $\pi_0$ is canonical right translation, $dn$ is the normalized radical Haar measure and $\mu_M$ is the chosen Iwasawa-compatible Levi Haar measure. The exponent comes from multiplying the normalized inducing factor $e_{\lambda+\rho_P}$ by the Iwasawa density $e_{-2\rho_P}$. This is a specialization of the averaged translated test construction in `AveragedTestKernel`.

Under `CanonicalDiscreteTraceClass` on $M$, `exists_hilbertSchmidt_parabolicKernel` realizes all these entries by a continuous operator-valued kernel. Its integral operator on the full $L^2(K,L^2_{\rm disc}(M))$ for probability Haar measure on $K$ is Hilbert–Schmidt. The theorem allows every complex parameter. An identification of the action on the induced subspace is a separate issue.

The proof of `exists_compact_kernel_support` thickens the closed support of $f$ on the left and right by $K$. Pullback along the closed parabolic embedding and the radical–Levi coordinate homeomorphism gives a compact set whose projections bound both integration variables uniformly. The proof then restricts $dn$ to the compact radical projection and transfers the Haar scalar of $\mu_M$ to that finite measure. This puts the integral in the form required by `CanonicalDiscreteTraceClass.exists_parameterKernel`. Extending the outer integral back to the entire radical uses pointwise vanishing off the projection.
