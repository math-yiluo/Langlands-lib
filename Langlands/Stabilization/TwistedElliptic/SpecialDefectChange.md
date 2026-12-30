# Comparing defects with a twist on both sides

`FactorChange.compare` is the group identity for comparing two existing solutions of the defect equations. The source equation is $p=aJD$. Toral actions in the translated coordinates satisfy $A U=\operatorname{Int}(D)B$. The correction $m$ is determined by $U(K)=Km$, and $A$ fixes $m$.

Substituting $AK=D B(K)D^{-1}m^{-1}$ in the translated equation gives
$$
p B(WK)(mD)^{-1}D'=p B(Y).
$$
Cancel $p$. As $B$ fixes $(mD)^{-1}D'$ and is injective, this gives $(mD)^{-1}D'=(WK)^{-1}Y$. The order of the factors matters, and the identity holds in an arbitrary group.

`LiftedConjugation.IsAction.push_injective` uses the action of the inverse element. `compare_defects` takes the three actions from the source via the cover equivalence. Galois compatibility identifies the middle action with conjugation by the Galois translate of the toral point. If the cover equivalence preserves and reflects the geometric subgroup, the Galois translate $W$ of the initial translating point is geometric. The displayed ratio then belongs to the geometric subgroup as well.
