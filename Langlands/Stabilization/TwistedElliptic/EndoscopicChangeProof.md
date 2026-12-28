# Naturality of the stable centralizer and the ambient edge

The theorem `Langlands.Stabilization.TwistedElliptic.endoscopicChange` proves `EndoscopicChangeStatement`. Its first assertion is the forward implication of `EllipticEndoscopy.mem_stableGroup_iso` from `StableGroupTransport`.

For the second assertion, `PreIndex.edge_naturality` starts with an inner abelianization witness for the target torus. From the canonical transport choose a geometric lift, a correction, and an induced cochain transport $\varphi$. Its map on degree zero agrees with the prescribed comparison $C$. Identify the two simply connected covers over the ambient group via `CommutatorLift.compare_cover`. In what follows all covering points are viewed in the source cover.

Write $(1,b,t')$ for the target ambient cycle. Denote by $e$ and $B$ the comparison isomorphisms on the torus and covering torus. With the displacement $d$ of `EndoscopicDisplacement`, choose

$$t=e^{-1}(t'),\qquad a_\sigma=B^{-1}\big(b_\sigma/d_\sigma(\sigma t)\big).$$

By `PreIndex.Lift.Correction.pull_cycle` in `EndoscopicCochainChange`, $(1,a,t)$ is an ambient cycle. In particular $r(a_\sigma)t=\sigma t$. The theorem `pull_edge` identifies its projected edge under $\varphi$ with that of the target cycle by an explicit total boundary.

It remains to verify the inner abelianization witness for the original adelic element. Let $X'$ be the target covering representative and $U$ the locally constant lift of the twisting cochain. Use the same $U$ after the cover isomorphism, which preserves its central discrepancy. For the comparison conjugator $x$ put $k(t)=m(x,i(t))$ as in `EndoscopicCoverChange` and take $X=X'k(t)$. The identity $p(k(t))i(t)=i'(t')$ preserves the linear part.

For a fixed $\sigma$, write $u$ for the diagonal point of $U_\sigma$. If $y'$ is the target lifted conjugation of $u$, the source lift is $y=k(t)^{-1}y'k(t)$ by `liftedConjugation_adjust`. Now `cover_change` gives $j'(b_\sigma)k(t)=\sigma(k(t))j(a_\sigma)$. Thus `pull_twist` verifies

$$Xy=X'y'k(t)=u\,\sigma(X')j'(b_\sigma)k(t)=u\,\sigma(X)j(a_\sigma).$$

This supplies every component of `HasInnerAb`. The source class with this witness and the equality of projected edges give `CommonEdge` in the required direction.
