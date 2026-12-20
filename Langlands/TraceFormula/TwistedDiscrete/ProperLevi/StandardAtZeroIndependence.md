# Change of parabolic for the standard global operators at zero

This module states `StandardAtZeroIndependenceStatement`. It concerns four
`InducingParabolic` presentations $P,P',Q,Q'$ of one Levi $M$, whose
completed spaces are `InducingParabolic.Space`. As in
`Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZero`, the
argument order of `X.IsStandardAtZero Y T` is source first, so $T=M_{Y|X}(0)$.
In the proper terms of Mœglin–Waldspurger X.5.1, $Q=u.P$ and $Q'=u.P'$ for a
second parabolic $P'$ with Levi $M$.

## Hypotheses

* The four compatibilities $Q\sim P$, $Q'\sim P'$, $P\sim P'$ and $Q\sim Q'$
  (`InducingParabolic.Compatible`, source first).
* Surjective complex linear isometries
  $I : H_Q\to H_P$, $I' : H_{Q'}\to H_{P'}$, $A : H_P\to H_{P'}$ and
  $B : H_Q\to H_{Q'}$, each standard at zero for its pair:
  $I=M_{P|Q}(0)$, $I'=M_{P'|Q'}(0)$, $A=M_{P'|P}(0)$ and $B=M_{Q'|Q}(0)$.

The statement does not assume that $Q$ is compatible with $P'$. Equality of
the Levi embeddings is transitive. The chart maps compose because
`realWeylParameter l c π'` is restriction of characters along `π' ≫ c ≫ l`
tensored with $\mathbb R$ and `P.l ≫ P.π = 𝟙 M`.

## Conclusions

1. **Cocycle relation.** $I'(By)=A(Iy)$ for every $y\in H_Q$. Mathematically,
   both sides are the standard operator $M_{P'|Q}(0)$ by the product law
   $M_{P'|Q}(0)=M_{P'|P}(0)\,M_{P|Q}(0)=M_{P'|Q'}(0)\,M_{Q'|Q}(0)$.
2. **Equality of the traces.** Let $\rho_P$ and $\rho_{P'}$ be right actions
   on $H_P$ and $H_{P'}$ (`InducingParabolic.IsRightAction`), let $\xi$ be a
   unitary character of $G(\mathbb A)$ and $\nu$ a measure on $G(\mathbb A)$.
   The actions used are the twists `characterTwist ρ ξ`, normalized by the
   field `IsRightAction.norm`, as in the proper terms. Their weak measurability
   for $\nu$ is a hypothesis, and the test operator does not depend on its
   proof. Let $T : H_P\to H_Q$ and $T' : H_{P'}\to H_{Q'}$ be surjective
   linear isometries with $T'(Ax)=B(Tx)$ (transport of $\gamma_\omega$). Let
   $S\subseteq H_P$ be a complete submodule whose image $A(S)$ is complete, and
   let $f$ be $\nu$-integrable. If the compression to $S$ of
   $\rho_P(f)\,I\,T$ is trace class, then the compression to $A(S)$ of
   $\rho_{P'}(f)\,I'\,T'$ is trace class, and the two operator traces
   (`operatorTrace`) are equal.

The second conclusion is that of `weightedTrace_independent`
(`Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Remainder`) for these
data. Its other two inputs are the cocycle relation and the intertwining of the
twisted actions by $A$. The latter holds because the standard operator at zero
commutes with right translation and with multiplication by a common character.
The subspace $S$ is arbitrary, so it can be the selected span of the proper
terms at $P$; then $A(S)$ is the corresponding span at $P'$.

This file states the result and does not prove it. The transport relation
$T'A=BT$ is a hypothesis.

## Sources and scope

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.5.1, pp. 1204–1206,
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`, fix a
parabolic $P$ with Levi $M$ and let $\gamma$ act on the space of $P$ by
$M_{P|u.P}(0)\,\gamma_\omega$. This module compares that construction for $P$
with the same construction for a second parabolic $P'$ with Levi $M$. Arthur,
*An introduction to the trace formula*, §7, Theorem 7.2(a) and (7.4),
p. 35 (PDF p. 47),
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`, gives the
functional equation $M(ts,\lambda)=M(t,s\lambda)\,M(s,\lambda)$ for standard
parabolics over $\mathbb Q$. For identity Weyl elements between parabolics with
Levi $M$ at $\lambda=0$ it reads $M_{P''|P}(0)=M_{P''|P'}(0)\,M_{P'|P}(0)$,
which gives the cocycle relation. Here the operators are those of
`StandardAtZeroStatement`, for independently presented parabolics over a
number field with the identity representative. The product law enters only at
zero, through the agreement `IsStandardAtZero`.
