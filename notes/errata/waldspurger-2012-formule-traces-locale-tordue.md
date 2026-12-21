# The conjugation scalar on lifted twisted normalizers

For the right covariance $\widetilde\pi(\gamma x)=\omega(x)\widetilde\pi(\gamma)\pi(x)$, conjugation carrying $\gamma$ to $g\gamma g^{-1}$ contributes $\omega(g^{-1})$ to the operator on a **lift**. This matters for nonquadratic $\omega$. Forgetting the lift modulo the unit circle removes the discrepancy.

## Sources and conventions

* J.-L. Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2, `waldspurger-2012-formule-traces-locale-tordue`, SHA-256 `1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`. See §2.8, pp. 40–41 for the two actions and transport, §2.9, p. 42 for essentiality, §2.11, pp. 45–46 for ellipticity and §2.12, p. 46 for the Levi normalizer action.
* C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`. See IV.1.1, p. 424, IV.1.2, pp. 427–429 and IV.1.4, p. 433. The last passage uses both conjugacy invariance and homogeneity of degree one in the phase.

## Comparing the formulas

Write $(A,\gamma)$ for a unitary lift normalizing a Levi $M$, with $\sigma(\operatorname{Ad}_\gamma x)A=\omega(x)A\sigma(x)$. The actions in §2.8, p. 40 send this pair to
\[
 (U A V\,\omega(h),\ g\gamma h)
\]
for left and right ordinary normalizer pairs $(U,g)$ and $(V,h)$. Conjugation by $(U,g)$ takes $(V,h)=(U^{-1},g^{-1})$. Thus the scalar is $\omega(g^{-1})$. The transport display on p. 41 and the analogous formula on p. 46 instead use $\omega(g)$. Identifying the transported representation by $U$ accounts for the conjugation $UAU^{-1}$, leaving the scalar unchanged.

Already for $g\in M$ take $U=\sigma(g)$ and $m=g\operatorname{Ad}_\gamma(g^{-1})$. Then
\[
 g\gamma g^{-1}=m\gamma,\qquad
 \sigma(m)A=\omega(g^{-1})\sigma(g)A\sigma(g)^{-1}.
\]
This is precisely the left translate of the original pair, so it represents the same lift. Using the scalar on p. 41 would instead give the original lift times $\omega(g)^2$.

## Split torus test

Take $M=G=\mathbb G_m$ over $\mathbb R$ with the twisting automorphism $x\mapsto x^{-1}$ and point $\delta$ implementing it. Let $\sigma(x)=|x|^i$, $\omega(x)=|x|^{-2i}$, $A=1$. The character $\omega$ is unitary and trivial on the fixed center $\{\pm1\}$. The operator relation follows from $\sigma(x^{-1})=\omega(x)\sigma(x)$. The inducing character is discrete modulo the center, the reflection subgroup is trivial and the fixed split Lie space is zero, as required for ellipticity. The ordinary lifted normalizer modulo $M$ consists of scalar phases acting trivially by conjugation, so the lift is essential.

For $g=\exp(\pi/4)$ the point $g\delta g^{-1}$ equals $g^2\delta$ and $\sigma(g^2)=i$. Transport by the scalar on p. 41 gives $\omega(g)=-i$. After dividing by the left translate this is the phase $-1$. Thus that formula would identify opposite phases of an essential lift and force the corresponding functions in IV.1.4 to vanish. With $\omega(g^{-1})=i$ the two operators agree, as required by the explicit twisted representation $\widetilde\pi(x\delta)=\sigma(x)$.

The correction concerns transport of lifted pairs. The right action and the intertwining relation on p. 40 are retained. The distinction disappears when $\omega^2=1$ or after projecting to the unlifted Weyl or R-element.
