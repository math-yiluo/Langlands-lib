# Finiteness and separation from the diagonal isomorphism

`Langlands.Stabilization.Vanishing.centreSplitting` proves `CentreSplittingStatement`. It separates the two uses of the support condition in Arthur, *A stable trace formula I. General expansions*, §9, pp. 116–117 and 126.

## Finiteness

`isTorusKernel_iInf` writes the intersection of the subgroups $L_i$ as the annihilator of the sum of their lattices of equations. In one direction, the kernel of the character contains every summand, so it contains their sum. In the other, restrict to a summand.

`CentreChart.finiteQuotient` takes a direction of this intersection. It belongs to the directions of every $L_i$, hence also of $R$ since the tuple is nonempty. Lift it to $x\in E$ by the chart. Its memberships say $x\in W_i$ for every $i$, so the class of $x$ modulo $U$ maps to zero. Injectivity gives $x\in U$. The original direction thus belongs to the directions of $G$. The finite relative index criterion in `Langlands.Endoscopy.Weighted.realDualTorus` applies to the two full algebraic subgroups, and `Subgroup.index_ne_zero_iff_finite` gives finiteness of the quotient.

## Separation

For a direction of $R$, take a lift $x\in E$. In `splittingDiagonal_separate`, surjectivity lifts the tuple with entry $[x]$ at $i$ and all other entries zero. Represent this preimage by $y\in E$. Then $x-y\in W_i$ and $y\in W_j$ whenever $j\ne i$.

`CentreChart.separate` maps $x=(x-y)+y$ back to directions. It uses monotonicity of `realSubtorus`, which follows by reversing inclusions twice on passing to equations and then to their annihilators. The sum maps to the product of subtori by `realSubtorus_sup`. The subtorus attached to the intersection of the complementary spaces is contained in each corresponding subtorus. Applying `realDualTorus` to identify these subtori with the identity components gives the desired inclusion. This argument needs no equality between an intersection of subtori and the subtorus of the intersection of their directions.
