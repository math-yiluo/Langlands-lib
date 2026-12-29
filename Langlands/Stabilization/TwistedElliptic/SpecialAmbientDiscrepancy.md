# The Galois discrepancy on the cover

Use the alignment $A$ and conjugating point $p$ of `SpecialAmbientGeometry`. For a correction $B$ the homomorphism `delta` from the ambient torus of $R$ to the covering torus of $S$ is

$$
 \delta_\sigma(x)= f_S(Z_\sigma(x))\,V_\sigma(v_R(x)).
$$

`delta_wide` evaluates it on $\sigma t$, commuting $v_R$ with Galois action. The purpose of the formula is to compare lifted conjugations before and after a Galois change of $p$.

Write $u=t_R(x)$, $P=\rho_S(p)$, $s=\sigma P$, and $d=t_{\mathrm{sc},S}(\delta_\sigma(x))$. Express $x$ as $\sigma z$ and apply $\sigma$ to the alignment formula at $z$. The discrepancy axiom and the covering torus square give

$$
 s u s^{-1}=\rho_S(d) P u P^{-1}.
$$

Rearranging this identity in `projected_delta` yields the projected commutator for $m=(\sigma p)^{-1}p$ and the morphism $x\mapsto p^{-1} d p$. By `LiftedConjugation.of_commutator`, conjugation by $t_R(x)$ on the cover sends $m$ to $(\sigma p)^{-1} d p$ on geometric adeles, with constants understood diagonally. This is `lifted_delta`.

The auxiliary `LiftedConjugation.map_cover` transports a lifted conjugation along a homomorphism of covers over the ambient group by applying the homomorphism to the same local witness.
