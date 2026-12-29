# Recovering an adelic commutator from its projection

Write $\rho:C\to G$ for the simply connected cover of the derived subgroup followed by inclusion. Let $T$ be connected reductive and $a:T_{\bar F}\to G_{\bar F}$ and $f:T_{\bar F}\to C_{\bar F}$ be group morphisms. Suppose a geometric point $m$ of $C$ satisfies

$$
 a(t)\rho(m)a(t)^{-1}=\rho(m f(t))
$$

for all geometric points $t$ of $T$. The lemma `LiftedConjugation.of_commutator` gives the exact lifted conjugation on geometric adelic points, sending the diagonal $m$ to $m f(t)$ under $a(t)$. This is used when $T$ is the ambient torus and $m$ measures the Galois change of a conjugating element.

`projected_family` upgrades the geometric identity to one of families over $T_{\bar F}$ by reducedness and extensionality on rational points over the algebraic closure. Use `exists_family` to lift the conjugation with constant input $m$. The two families on the cover agree after projection, and both give $m$ at the identity, where the trivial lift suffices. The rigidity lemma `family_ext` identifies the families. Finally evaluate at the geometric adelic point via the affine base change equivalence and use a local lift of $a(t)$ to obtain the witnesses in `LiftedConjugation`.
