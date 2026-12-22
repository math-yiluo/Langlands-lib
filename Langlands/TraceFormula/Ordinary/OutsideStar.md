# Opposite adjoint weights and conjugate transpose

This calculation gives a sufficient condition for the opposite Euler factors in the weight decomposition of Arthur, *A stable trace formula I. General expansions*, §3, pp. 42–45. It uses the matrix model of `AdjointTest`, with an explicit compatibility hypothesis on that model.

`inverseTest` replaces the character $\alpha$ by $\alpha^{-1}$ and keeps the same ambient group. `StarCompatible` assumes that the group is closed under conjugate transpose and that for each $z$ in the fixed central group there is a $w$ in that group satisfying
$$
(w^*)^{-1}=z,\qquad \overline{\alpha(w)}=\alpha(z)^{-1}.
$$
For a tangent curve $c$ at the identity, differentiating $c(\bar t)^*$ gives the conjugate transpose of its velocity. The identity $\operatorname{Ad}((w^*)^{-1})(X^*)=(\operatorname{Ad}(w)X)^*$ carries the weight equations to those for the inverse character. This gives the conjugate-linear equivalence `starEquiv`.

`UnitaryClass` requires $g$ and $(g^*)^{-1}$ to be conjugate by an element $u$ of the dual group. Under this hypothesis, conjugation by $u$ after `starEquiv` intertwines the two actions of $g$. In `euler_star` a basis transported through the conjugate-linear equivalence turns the two operator matrices into entrywise conjugates. Taking determinants of $1-zA$ yields `StarCompatible.euler`. These matrix hypotheses remain to be verified for a given family of automorphic parameters.
