# Finite differences on a compact quotient

Let $Z$ be a continuous open surjection from an additive topological group $A$ onto a compact topological group $G$. Fix $d\in A$ and $a\in G$ such that $Z(x+d)=Z(x)a$. Let $f$ be a real function on $A$ that is constant on the fibers of $Z$ and continuous at a residual set of points.

Write $\Delta_b f(x)=f(x+b)-f(x)$. For a list $D$ of directions, `wallDifferences` applies the operators $\Delta_b$ successively in list order. For the empty list it returns $f$.

`RecurrentDifferenceStatement` assumes that for each $b$ in the list, $f(x+b)=f(x+d)$ on a residual set, and that the resulting mixed difference vanishes on a residual set. It concludes $f(x+d)=f(x)$ on a residual set. Here residual means that the complement is meager.

This auxiliary result is motivated by comparing two crossings of the same root wall in a gallery. In that setting logarithms of nonzero absolute values of rational weights can be continuous only on a regular locus. Compactness of the unitary parameter quotient provides recurrence without a global boundedness assumption on the logarithms.
