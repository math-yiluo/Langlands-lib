# Intersecting the stable centralizer with the ambient torus

Let $q$ lie on the admissible torus $T$ and let $I_q$ be a stable model. Write $H=T^\theta$ for the full fixed group. The argument identifies the toral subgroup needed to use the same quotient $T/H$ for the two complexes of `EndoscopicRestriction`.

## One inclusion without generation hypotheses

`EndoscopicTorus.stable_inter_le` proves $I_q\cap T\subset H$. Over the algebraic closure, the stable group lies in the fixed subgroup for $\operatorname{Ad}(q)\theta$. For a test point $x$ on the torus, the constant point $q$ commutes with $x$. Consequently the equation $q\theta(x)q^{-1}=x$ is equivalent to $\theta(x)=x$. This is `mem_fixed_iff_of_torus`. Fixed subgroups and intersections commute with base change, and fpqc descent reflects containment in the represented subgroup $H$.

## Identifying the toral subgroup

Suppose $H\subset I_q$ and the chosen maximal torus of the simply connected derived cover of $I_q^\circ$ maps into $T$. Write $Z$ for the centralizer of its image in $I_q$. Then $H\subset Z$ by commutativity of $T$. If the stable model with its original resolution has a connected enlargement, `Enlargement.toralCentralizer_commutes` shows that $Z$ centralizes $H$. The given torus resolution for $H$ identifies its centralizer in $G^*$ with $T$ by `T.toral` and `T.R.centralizes`. Hence $Z\subset I_q\cap T\subset H$. This proves `EndoscopicTorus.toralCentralizer_eq` under the indicated hypotheses.
