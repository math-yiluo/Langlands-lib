# Hilbert–Schmidt tests for the induced right action

Let $X$ specify a parabolic and its induction data. Let $\rho$ be a realization of `X.IsRightAction` on the completed weighted space of inducing forms. Thus right translation acts at spectral parameter zero and the inducing functions already contain the half modulus. For a smooth compactly supported adelic test $f$, `inducedTestOperator` is the bounded operator
\[
     \rho(f)y = \int_{G(\mathbb A)} f(g)\rho(g)y\,dg
\]
with ambient Haar measure and vectorwise integration.

`hasHilbertSchmidtTests_of_sections` proves that every such operator is Hilbert–Schmidt under two hypotheses.

* The canonical discrete spectrum of the Levi satisfies `CanonicalDiscreteTraceClass`.
* For each inducing form and each point of the maximal compact subgroup $K$, the normalized Levi section belongs to the discrete spectrum of the Levi.

The second hypothesis concerns membership in the discrete subspace of the canonical Levi quotient. Square integrability of each section alone gives a vector in the full quotient space.

## Compression

Write $V$ for the discrete Levi subspace. For any continuous operator kernel $T$ on $K\times K$ whose entries on $V$ agree with `parabolicKernelEntry` at parameter zero, let $B_T$ be its integral operator on $L^2(K,V)$ for Haar probability. Under the section hypothesis, `exists_kernel_compression` gives a linear isometry $J$ from the induced space into $L^2(K,V)$ with
\[
      \rho(f) = J^* B_T J.
\]

The proof uses the compact realization `exists_compactPicture`. If $C>0$ is its measure comparison constant, $J$ sends each inducing form to $\sqrt C$ times its compact section. The same $C$ occurs in the integral formula for translated matrix coefficients. The proof of `inner_inducedTestOperator` integrates these coefficients against $f$. The integrand is continuous with support in $\operatorname{tsupp}(f)\times K$, so Fubini moves the group integral inside. This gives the pairing against `leviConvolution`. The formula only uses the right translation law on the original form and does not assume that its translates are compact finite.

By `leviConvolution_eq_kernel`, the inner convolution agrees with the integral of the parabolic kernel. The lemma `kernel_section_ae` uses almost-everywhere representatives of the input and output of $B_T$ and moves the isometric inclusion of $V$ through the integral. This proves the required coefficient identity, with the two square roots accounting for $C$. The lemma `ext_of_form_coefficients` applies density of the span of inducing forms in both variables to obtain equality of bounded operators.

Finally `exists_hilbertSchmidt_parabolicKernel` supplies $T$ with $B_T$ Hilbert–Schmidt under the Levi trace-class hypothesis. The ideal property under bounded precomposition and postcomposition gives the conclusion. No surjectivity of $J$ is needed.
