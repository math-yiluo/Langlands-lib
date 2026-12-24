# Nontriviality of the obstruction character

`leviObstruction` proves `LeviObstructionStatement`. It implements the reduction to the simultaneous coset calculation in Arthur, *A stable trace formula I. General expansions*, §9, pp. 117–118 and 126–127. Use the [notation and inputs of the statement](LeviObstruction.md), and write $A_i=C_i^\circ$.

## Fixed centres

`LeviCentres.separation` builds a `CentreChart`. The two coroot subsystem comparisons give $C\subseteq C_i\subseteq Z(\widehat R_{\rm sc})^\Gamma$. The ambient centre is a character kernel by `pinnedFixedCentre_eq_latticeAnnihilator`. The corresponding description for each placed fixed centre follows from `placedFixedCenter`. For the real subspaces take the inverse images of the directions of $C$ and $C_i$ under the given coordinate map. The range equality and the diagonal isomorphism in `Splits` now give the hypotheses of `centreSplitting`. This yields finiteness of (9.3) and
$$
 A\subseteq A_i\cdot\bigcap_{j\ne i} A_j.
$$

## Arithmetic

`LeviPullbacks.diagonal` applies the local pullback formula at a global central point $d$. The equality of the two ambient coordinates is `onTorus_localPoint`. Consequently `LeviPullbacks.product` replaces each Levi value by the ambient value. The support of those ambient values lies in $V$ by triviality off $V$. Thus the product indexed by the subtype of places in $V$ is the finite product over $V$, which equals the all-place product. Reciprocity makes it one.

`LeviPullbacks.obstruction` contraposes the sufficiency direction of Corollary 4.2, supplied in `classification`. Since there is no global transport, some $v$ and some $z\in\widehat Z_{\rm sc}^{\Gamma_v}\cap A$ have ambient value different from one. Triviality off $V$ gives $v\in V$. The point lies in the ambient centre, and its membership in $A$ implies global invariance by the action compatibility `stable`. It therefore gives $d\in C\cap A$ with the same underlying point. The diagonal identity at $v$ gives a nontrivial local Levi value at $d$.

## Quotient and cancellation

Apply `Langlands.Stabilization.Geometric.leviCharacter` with the subgroups $C_i$, $A_i$, the denominator $C$ and $Z=C\cap A$. The inclusion above gives separation for $Z$, and `localComponent` shows that each restricted character kills $A_i$. The two arithmetic results give the denominator relation and the witness in $Z$. The simultaneous coset argument in `leviCharacter` supplies the nontrivial quotient character, its formula on representatives and cancellation. In Arthur's calculation on p. 127 the exceptional coordinate of $a^i$ is $j=i$, as needed for (9.14).
