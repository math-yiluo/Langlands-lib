# Forward square integrability at a maximal face

For a continuous rational-invariant function $f$ and maximal face $S$, `maximalFaceProfile` is the normalized constant term

$$
u(y,t)=\sqrt{\delta_S(t)}\,f_S(z_S(t,y)).
$$

Here $t$ is the real coroot coordinate and $y$ consists of a norm-one Levi point and a compact coordinate, with `leviCompactMeasure`. `memLp_maximalFaceProfile` assumes the one-sided diagonal cutoff integrals of `HasMaximalCutoffIntegrals` exist for one truncation parameter $T$. It proves that for almost every $y$, **every** $a\in\mathbb R$ and $b>0$ give

$$
\int_0^\infty |u(y,a+bt)|^2\,dt<\infty.
$$

## Proof

The density is continuous by its exponential formula, and the split point is continuous by the coroot chart. Continuity of the constant term gives joint continuity of $u$.

Above the cutoff $\omega_{\alpha_S}(T)$, averaging the one-sided product along the radical gives $|f_S|^2$. The split pairing theorem in `AdelicParabolicQuotientSplitPairing` gives integrability over $y$ for almost every split coordinate. The measure-preserving identification of a singleton coordinate space with the real line transfers this assertion to $t$. Multiplication by the density yields integrability of $|u|^2$ in $y$ for almost every $t$ above the cutoff.

`maximalFacePairing_diagonal` identifies the integral of this square with the norm of the diagonal pairing. Its outer integrability is the conclusion of `exists_maximalFaceIntegral`. The proof uses both integrability assertions to apply Fubini in `ae_memLp_forward_of_diagonal`. For each $y$ in the resulting full-measure set, the integral on the tail remains finite under any positive affine reparametrization. Continuity controls the remaining compact interval. This order of the argument keeps the exceptional set independent of $a$ and $b$.
