# Corrections for inner comparisons of torus resolutions

`innerCorrection` proves `InnerCorrectionStatement` from `InnerComparison`. For any alignment of the two resolutions the construction supplies the three locally constant families of geometric homomorphisms required by `TorusResolution.Alignment.Correction` in `RationalTransport`. This is an internal construction from the two conjugation identities in the comparison and the exactness properties of the resolutions.

## A stable normalizer for each Galois element

Let $e$ denote the geometric comparison, $d_\sigma$ the conjugator on the ambient group and $c_\sigma$ the stable conjugator on the subgroup. The comparison induces an isomorphism on the subgroups. Thus the images $e(\sigma g)$ of source subgroup points run through the target stable subgroup. The two conjugation identities imply that $c_\sigma d_\sigma^{-1}$ commutes with all these images.

As in `StableModel.mem_centralizer_of_centerJ`, reducedness of the geometric subgroup and equality on geometric points give commutation on every test scheme. The description of the target torus as a centralizer then puts the ratio in that torus. The ratio commutes both with its points and with the stable aligning element $k$ viewed in the ambient group. Consequently $c_\sigma$ can replace $d_\sigma$ on the source torus. Writing $a$ for the aligned isomorphism of tori, the element
\[
 n_\sigma=\sigma(k)c_\sigma^{-1}k^{-1}
\]
carries $a(\sigma x)$ to $\sigma(a(x))$ by conjugation. It is a stable normalizer, locally constant in $\sigma$.

## The first discrepancy and the centre

`InnerCorrection.correction_of_normalizers` starts with any alignment over a geometric isomorphism of ambient groups and a locally constant family of normalizers in the target subgroup image satisfying this conjugation identity. It requires an `AdelicPair` for the target resolution and divisibility of its geometric quotient kernel modulo the ambient centre. For a stable model `enlargement_nonempty` and `ker_divisible_mod_center` supply these hypotheses.

Apply `TorusResolution.NormalizerLift.correction` to a subgroup point lifting $n_\sigma$. Pull the resulting homomorphisms back by $a$ and the aligned quotient isomorphism to obtain $Z_\sigma$ and $V_\sigma$. Their images under the covering maps give exactly $\sigma(a(x))/a(\sigma x)$ when evaluated on the Galois translates of $x$ and its quotient. The alignment respects the quotient and preserves centrality. Hence $Z_\sigma$ is trivial on central points of the source torus in the kernel of the quotient. The local constancy of both families follows by making the choice once for each value of $n_\sigma$.

## Descent of the second difference

Use Galois conjugation on geometric homomorphisms to form
\[
 D_{\sigma,\tau}=Z_{\sigma\tau}/({}^{\sigma} Z_\tau\, Z_\sigma),
 \qquad B_{\sigma,\tau}=({}^{\sigma} V_\tau\, V_\sigma)/V_{\sigma\tau}.
\]
For the source quotient $v$ and target covering maps $f,r$, applying the first discrepancy twice and comparing with $\sigma\tau$ gives $r f D_{\sigma,\tau}=r B_{\sigma,\tau} v$ on geometric points. The kernel of $r$ has bounded exponent. Taking roots in the source torus gives $f D_{\sigma,\tau}=B_{\sigma,\tau} v$ there. In particular $r f D_{\sigma,\tau}$ is trivial on the kernel of $v$. The central vanishing for $Z$ passes to $D$ because the kernel and centrality are preserved by Galois action.

These are the two tests of `TorusResolution.Alignment.factor_difference_of_divisible`. They give $W_{\sigma,\tau}$ with $W_{\sigma,\tau}v=D_{\sigma,\tau}$. The difference is locally constant in both variables by `GeometricEvaluation.lc_conjugate` and the local constancy of $Z$. Choosing a factor for each difference preserves local constancy. Surjectivity of $v$ on geometric points gives $f W_{\sigma,\tau}=B_{\sigma,\tau}$ there. Evaluating at $\sigma\tau x$ yields the second identity of the correction.
