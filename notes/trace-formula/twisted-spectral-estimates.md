# Twisted spectral estimates and the normalized discrete terms

The derivative count in the fine spectral expansion is the dimension of the **twisted** height quotient. This affects both the expression under the trace and the change of variables used to bound its integral. The distinction already appears for the diagonal torus of $\mathrm{GL}_3$.

## Where the two arguments diverge

The following locators use printed pagination. The source identifiers distinguish the two texts by Parab and the two pairs of authors with similar initials.

| Source | Passage | Use |
| --- | --- | --- |
| A. Parab, `parab-1710-08885-v3-article`, [arXiv v3](https://arxiv.org/abs/1710.08885v3), journal [DOI](https://doi.org/10.1007/s00209-019-02290-0) | Theorem 7.2 and opening of proof, p. 35, before Theorem 7.3 | Claims equality with the ordinary operator restricted to the twisted parameters. The locator is for the preprint. |
| A. Parab, `parab-2018-purdue-dissertation`, [Purdue dissertation](https://docs.lib.purdue.edu/open_access_dissertations/2040/) | Theorem 7.2.2 and opening of proof, p. 49 (PDF p. 58) | Makes the same identification in discussing (7.1). The article instead refers to (13). |
| W. Müller and S. Wakatsuki, `muller-wakatsuki-2607-18870-v3`, [arXiv v3](https://arxiv.org/abs/2607.18870v3) | Theorem 8.1, pp. 12–13, Remark 8.2, p. 13 | Replaces that step with a formula on the induced fan. |
| T. Finis, E. Lapid and W. Müller, `finis-lapid-muller-2011-spectral-absolute`, [Annals 174 (2011)](https://doi.org/10.4007/annals.2011.174.1.5) | Proposition 1, p. 183, §5.1, pp. 187–188 | Gives the one-variable integral estimate for each adjacent intertwiner and the ordinary trace-norm argument. |

Write $M\subset L$ and let $\widetilde L$ be a twisted Levi with underlying Levi $L$. Use invariant Euclidean structures to express quotients by orthogonal complements. Put
$$V=\mathfrak a_{\widetilde L}/\mathfrak a_{\widetilde G},\qquad m=\dim V.$$
Here the two twisted height spaces are the corresponding fixed spaces. The ordinary expression involves $\dim(\mathfrak a_L/\mathfrak a_G)$ derivatives. Specializing its spectral variable does not change how many derivatives were taken in forming the operator.

For $G=\mathrm{GL}_3$, take $M=L$ the diagonal torus and the pinned inverse-transpose automorphism, with conjugation by an antidiagonal matrix. On heights it acts by $(x,y,z)\mapsto(-z,-y,-x)$. The ordinary quotient by the scalar line has dimension two. The fixed torus heights are $(x,0,-x)$ and the fixed scalar height space is zero, so $m=1$. Both simple coroots have the same nonzero projection $(1/2,0,-1/2)$. This calculation rules out using the ordinary derivative count as a proof of the twisted formula. It does not evaluate an individual automorphic operator.

## The replacement and the bound

In Müller–Wakatsuki §8, apply the compatible-family formula to the ordinary fan modulo $\mathfrak a_M^L\oplus (1-θ_L)\mathfrak a_L$. Proposition 5.3 identifies the resulting fan. In the notation of §8, $B_{P,\widetilde L}$ consists of ordered $m$-tuples of positive coroots whose images in $V$ form a basis. General position is tested modulo the same subspace. The choice of adjacent walls $X_{\widetilde L,\mu}(\beta)$ depends on this general position. Arbitrarily choosing one wall for each root only suffices for bounding a given product.

Theorem 8.1 expands $\mathcal M_{\widetilde L}(P,\lambda)$ as a sum over these tuples. For $X=(P_j|_{\beta_j}P'_j)_j$, the summand has coefficient $\operatorname{covol}(\bar\beta)/m!$. It starts with $M_{P_1|P}^{-1}$, inserts $\delta_{P_j|P'_j}=D_{\varpi_j}M_{P_j|P'_j}$ in order, joins consecutive derivatives by $M_{P'_j|P_{j+1}}$, and ends with $M_{P'_m|P}$. The differential direction pairs to one with $\beta_j^\vee$. In dimension zero the empty product is the identity. In positive dimension the connecting intertwiners are unitary on the imaginary axis. This leaves $m$ derivative norms and a finite coefficient. The proof on finite isotypic spaces and regular parameters still needs the analytic continuation and domain arguments when used on Hilbert spaces.

Here is the scalar estimate behind Müller–Wakatsuki Theorem 11.1, pp. 14–16. Fix the level, a discrete inducing isotype $\pi$ and a compact type $\tau$. Set $D=1+\lambda_\pi^2+\lambda_\tau^2$ and let $d_{\pi,\tau}$ be the dimension at this level and type, including multiplicities. Use the coordinates $s_j=\langle\lambda,\bar\beta_j^\vee\rangle$ on the imaginary dual of $V$. Their joint map is invertible. For Lebesgue measures in orthonormal coordinates its absolute Jacobian is the projected covolume, so the inverse change cancels the covolume in the coefficient. Other Haar normalizations need their density factors.

On the block, write $g_j(s_j)$ for the adjacent derivative norm. Proposition 1 of Finis–Lapid–Müller supplies bounds of the form
$$\int_{i\mathbb R}g_j(s)(1+|s|)^{-N_j}\,ds\le C_j D^{b_j}.$$
The one-coordinate dependence comes from rank one. With $\mu$ the eigenvalue of $1-\Omega+2\Omega_{K_\infty}$, (11.1) gives $|\mu|^2\ge (D+\|\lambda\|^2)/4$. For $a\ge0$ choose $k\ge a+\sum b_j+\tfrac12\sum N_j$. Then
$$|\mu|^{-2k}\prod_j(1+|s_j|)^{N_j}\le C_{k,\beta} D^{-a-\sum b_j}.$$
Indeed $1+|s_j|\le C_\beta(D+\|\lambda\|^2)^{1/2}$ and $D\ge1$. Tonelli in the $m$ independent coordinates bounds the integrated block trace norm in (11.2) by $C d_{\pi,\tau}D^{-a}$. For $m=0$ the spectral measure on the zero-dimensional coordinate space has mass one in the indicated normalization. Summability of these dimension-weighted powers for sufficiently large $a$ is a separate spectral counting theorem, cited on p. 16 as Müller, *The trace class conjecture in the theory of automorphic forms II*, Corollary 0.3.

The passage back to the original test uses the conjugated level, the unitary operator $U_P$, the trace ideal inequality and the $L^1$ norm of the differentiated test. Thus a bound for the rank-one integrals alone cannot supply the continuity of the seminorm. Theorem 13.1, p. 18, uses the combinatorial formula and this absolute convergence in the prior spectral expansion, then density to extend the distribution. Its finite outer sums still contain Hilbert spaces with infinitely many possible discrete types.

## Scope of the estimate

Müller–Wakatsuki §2 and Remark 2.1, p. 3, assume a component of a reductive algebraic group with an $F$-point. Section 12, p. 17, assumes a **trivial auxiliary unitary character**. Section 10, p. 14, uses $\widetilde G(\mathbb A)^1=G(\mathbb A)^1\delta$ with the ordinary norm-one group, left finite-level invariance and all right-invariant derivatives in $L^1$. The following comparisons are necessary in applying the method beyond that setting.

* A rational origin identifies a bitorsor with a chart $g\delta$. One must transport conjugation, rational normalizers, parabolics, fans, measures and the kernel to that chart, including a proof of independence of the chosen origin. Finite order on the split centre alone gives no finite-order lift of the whole automorphism.
* For $\omega\ne 1$, the transfer multiplies by $\omega(u^{-1}g\gamma)$. Verify invariance under $M(F)U_P(\mathbb A)$, the inducing character on all of $A_M$, the two completed norms, conjugated compact levels, the smooth character shift and its Casimir effect. The scalar absolute value of the multiplier is one, but derivatives of a product include derivatives of that multiplier. The estimate needs a comparison of the resulting seminorms and of the discrete spectral count, including residual isotypes.
* Identify the required tests with the actual smooth level spaces, prove the density used in the extension and handle the extra split directions if quotienting only by $A_{\widetilde G}$. The noninvariant trace estimate must also be propagated through the invariant weighted characters for quasi-automorphic outside data in Mœglin–Waldspurger X.4.9 and X.5.2 (pp. 1206–1207 for the latter).

## Central and Fourier normalizations

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, `moeglin-waldspurger-2016-twisted-stabilization-2`, X.5.1, pp. 1203–1206, specify $\chi_G(\theta z)=\chi_G(z)\omega(z)$ and $\chi_G|_{A_G^\theta}=1$. This forces $\omega$ trivial on the fixed centre. In logarithmic coordinates a period $n$ gives $B=n^{-1}\sum_{j<n}j\theta^j$ and $P=n^{-1}\sum_{j<n}\theta^j$. Then $B(\theta-1)=1-P$, so composing the central restriction of $\omega$ with $B$ gives the normalized character. Extend by projecting to $A_G$ via `positiveCentreLogEquiv` in `Langlands.Global.AdelicPrincipalQuotientProduct`.

The Weyl count in `Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Weight` gives $w(M)^{-1}$ for the stated orbit convention, correcting the printed factor on p. 1205. Pair this with $|\det(u-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1}$. The separate $|\det(1-\theta\mid\mathfrak a_G/\mathfrak a_{\widetilde G})|^{-1}$ of p. 1206 occurs once in `normalizedTest` in `CanonicalSelectedFourier`. For the diagonal torus of ordinary $\mathrm{GL}_2$ the regular reflection has coefficient $1/4$. For the pinned contragredient twist, compose it with the exchanging Weyl element so the action is minus identity on both torus coordinates. The proper coefficient is again $1/4$ and the additional central factor is $1/2$.

Write $\lambda=i\ell$. Tensoring by $\lambda$ also changes $c^V$ to $c^V\otimes\lambda$ on the unramified side. For a height $a$, `heightFourier` in `SelectionFourierCoefficient` has kernel $\exp(-2\pi i\langle a,p\rangle)$. Thus take $\ell(a)=-2\pi\langle a,p\rangle$ for the positive character phase, with dual measure transported along this identification. In orthonormal Lebesgue coordinates $dp=(2\pi)^{-\dim V'}d\ell$ for the Fourier height space $V'=\mathfrak a_{\widetilde G}$. The origin height $x_0$ contributes $\exp(i\ell(x_0))$ after the height projection. The coefficient at $X$ uses the separate external phase $\exp(-i\ell(X))$.

`ProperLevi.FourierInput` in `ProperLevi.Normalized` asks for trace class at **every** Fourier parameter and at the zero-height slice, and summability of the integrals of the absolute diagonal entries on the selected space. An integrated trace-norm estimate gives an almost-everywhere result. Pointwise estimates and the slice bound remain necessary. With measurable diagonal functions, an integrable trace-norm majorant bounds every finite subsum of the absolute diagonal integrals by the same constant. This gives the required summability even without countability of the Hilbert basis. Fixing the infinitesimal character and outside Hecke data does not bound all archimedean compact types.

## The geometric root-cone hypothesis

The article's Theorem 4.1 (p. 11) assumes Lemma 4.5 (p. 15). The dissertation's Theorem 4.1.1 (p. 17) assumes Lemma 4.3.2 (pp. 21–22). Both require, for each nonidentity Weyl element $w$, an open cone of dominant parameters with
$$\langle\lambda-\theta_0^{-1}w^{-1}\lambda,\varpi_\beta^\vee\rangle>0
\qquad(\beta\in\Delta_0^{Q(w)}).$$
See article (8) and dissertation (4.2). Article §6, p. 25, describes the split case analysis and explicitly leaves the general nonsplit simple case open there. Its Lemma 6.1 treats cyclic permutation of identical factors. In the dissertation these are Chapter 6, pp. 35–45 and following, and Lemma 6.1.1, p. 35. A particular restriction-of-scalars or nonsplit application needs a comparison of its relative roots and action with a case proved or an independent proof of the cone inequalities. This geometric hypothesis plays no role in the scalar spectral estimate above.
