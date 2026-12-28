# Reductivity in the elliptic recursion

For a connected complex reductive matrix group \(G\) and an element
\(s\in G\) of finite order, `reductive` proves that the usual
identity component \(H\) of its centralizer is reductive. Algebraicity
follows from `EllipticLift.algebraic_cent` and `Algebraic.neutral`.
The tangent matrices of \(H\) are exactly those of \(G\) fixed by
conjugation by \(s\). This follows by conjugating exponential curves
and using their connectedness. The stronger `normalizing` allows
any finite-order matrix whose powers normalize \(G\). Conjugation
by each power then preserves the tangent space by `adj_mem`.

Let \(U\) be a normal algebraic unipotent subgroup of \(H\).
Each tangent matrix \(X\) of \(U\) is nilpotent and trace orthogonal
to the tangent space of \(H\) by `UnipotentTangent`. For any tangent
matrix \(Y\) of \(G\), sum its conjugates by the powers of \(s\)
over a period of length \(k>0\). This sum is fixed and pairs to zero
with \(X\). All its summands pair equally with \(X\), so
\(k\operatorname{tr}(XY)=0\). Thus \(X\) belongs to the trace
radical for \(G\). `TraceRadical.trivial` gives \(X=0\), and
`UnipotentTangent.eq_bot` then gives \(U=1\).

For the elliptic recursion, `EllipticLift.finite_order` supplies the
period using the full enumeration hypothesis. `reduce` discharges
the centralizer reductivity hypothesis of `TorusImageProof.reduce`.
It retains torus conjugacy, the enumerations and choices, the torus
comparison, central quotient realizations and the disconnected
comparison for the recursively defined constants.
