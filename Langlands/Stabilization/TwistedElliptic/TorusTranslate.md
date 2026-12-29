# Translation by the full dual torus

Let $j$ and $s$ be the embedding and lift of a [matrix twist](MatrixTwist.md).
For a point $d$ of the dual torus, `MatrixTwist.translate` replaces $s$ by
$j(d)s$. The conjugation action on the torus stays the same by commutativity.
`translate_semisimple_iff` proves that $j(d)s$ is semisimple if and only if
$s$ is semisimple.

Indeed, `power_conjugation` computes the action of $s^m$ by precomposition
with the $m$-th power of the lattice automorphism. By `MatrixTwist.twist_finite`
there is a positive $m$ for which $s^m$ centralizes the torus. Induction
in `power_translate` gives $(j(d)s)^m=j(t)s^m$ for a torus point $t$.
If $s$ is semisimple then so is $s^m$, while the weight diagonalization of
$j$ proves semisimplicity of $j(t)$. Their product is semisimple since the
two factors commute. Apply
[`BaseChange.isSemisimple_of_isUnit_of_pow`](../../BaseChange/TwistedCharacter/SemilinearDegeneration.md)
to the invertible operator over $\mathbb C$ and then translate by $d^{-1}$
for the converse. The matrix $s$ itself need not have finite order.
