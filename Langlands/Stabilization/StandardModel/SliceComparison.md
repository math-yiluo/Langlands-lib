# Comparison of the two regular averages

`RegularSlice.compare` compares the two signed regular averages under the
matrix structure and folding hypotheses, given connected lifts for the fixed
Weyl group. The connected expression depends only on the component, so the
proof evaluates it at the chosen normalizing element $s$.

Write $A$ for the slice torus and $T$ for the ambient torus. Choosing the
chamber by restriction makes the twist preserve positive roots. By
`matches_of_ordered`, the ambient parity character restricts to the slice
character on $A$ and is trivial on the displacement image
$R=\{s^{-1}xsx^{-1}:x\in T\}$. Triviality on $T[2]$ implies triviality
on $A[2]$. The converse can fail because a point $v\in A$ with $v^2\in R$
need not belong to $A[2]$.

Suppose the ambient test fails. If the slice test also fails, the twisted
average is zero by definition. Otherwise `Matches.ambient` gives, by
contraposition, a point $v\in A$ with $v^2\in R$ at which the slice
character is nontrivial. Choose $x\in T$ whose displacement is $v^{-2}$.
Left multiplication by $x$ permutes the lifts modulo $A$ and multiplies
their signed sum by this character value. Hence the sum vanishes
(`twisted_zero` in [SliceTranslation](SliceTranslation.md)).

Thus `twisted_formula` and `ChartWeyl.connected_formula` express both
averages using the ambient test. When it holds, `slice_sign` and
`fixed_rank` give the common sign $(-1)^{\dim A}$, since the fixed
lattice has rank $\dim A$. `RegularSlice.fixed_count` equates the regular
proportion on the slice with that on the commuting Weyl subgroup, and
`ChartWeyl.Data.folded` equates the latter with the regular proportion
in the twisted Weyl coset. Multiplication by the common sign proves
equality of the averages.
