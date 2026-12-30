# Dual localization kernels and z-extensions

Let $p:H\to G$ be a morphism of connected reductive groups over a number
field. Suppose that $p_*:\pi_1(H)\to\pi_1(G)$ is surjective and its
kernel has a finite basis permuted by the absolute Galois group.
`dualCentreShaMap_bijective_of_permutation` proves that restriction
along $p_*$ induces a bijection

$$
\operatorname{DualCentreSha}(G)\longrightarrow
\operatorname{DualCentreSha}(H).
$$

These groups are kernels of localization in degree one for the complex
dual centres. The proof specializes `Descent.centreLocalization` to the
two fundamental groups and identifies the map on cohomology with the
restriction defining `Singular.dualCentreShaMap`.

For a z-extension with induced central torus $Z$,
`centralTorusFundamentalExactness.zExtension` identifies $\pi_1(Z)$ with
the kernel of $p_*$ and gives surjectivity of $p_*$. The permuted basis
of the fundamental group of an induced torus is finite by finite
generation. Transporting this basis to the kernel preserves the
permutation property by Galois equivariance of the inclusion.
`zExtensionCentreEquiv` packages the resulting additive isomorphism,
`zExtensionCentreEquiv_apply` describes its forward map, and
`card_dualCentreSha_zExtension` gives equality of the orders.
