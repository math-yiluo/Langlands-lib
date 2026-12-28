# A normal unipotent group from a filtration

Let \(S\) be the subspace of matrices lowering a given flag after
every conjugation by the group \(G\). The elements \(g\in G\) with
\(g-I\in S\) form a normal unipotent subgroup. Multiplication uses
closure of \(S\) under products. Inversion uses the finite geometric
series for the nilpotent matrix \(I-g\).

When \(G\) is algebraic this subgroup is algebraic. Each linear
functional annihilating \(S\), evaluated at \(g-I\), is a polynomial
in the entries of \(g\). The double annihilator criterion gives the
required membership test. Its usual identity component is algebraic
by `Algebraic.neutral` and remains normal by continuity of conjugation.

If \(X\) is tangent to \(G\) and lies in \(S\), the exponential
series after its constant term takes values in \(S\). The whole
curve therefore belongs to that subgroup and, by connectedness, to
its identity component. For reductive \(G\) the latter is trivial.
Differentiating the constant curve at zero gives \(X=0\).
