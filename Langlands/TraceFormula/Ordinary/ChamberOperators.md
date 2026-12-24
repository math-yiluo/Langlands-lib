# Weighted operators of induced chamber families

In the splitting of the operator family on p. 48 of Arthur,
*A Stable Trace Formula I*, §3, the second factor contributes a weighted
operator for every intermediate Levi. This module constructs such
operators from the scalar limits in `ChamberDescent` when all matrix
coefficients form smooth families on a Hilbert space.

For a family of bounded operators $T_i$ on a complex Hilbert space,
`exists_operator_of_weak_limit` assumes
$$
\langle z,T_i y\rangle\longrightarrow f(z,y)
$$
for all $z,y$ along a nontrivial countably generated filter. The proof
uses `continuousLinearMapOfTendsto`, a consequence of uniform boundedness,
on each variable separately. Thus $f(z,\cdot)$ and the conjugate of
$f(\cdot,y)$ are continuous linear functionals. Riesz representation of
the latter gives $A y$ with $\langle z,A y\rangle=f(z,y)$. Testing
against all $z$ proves linearity. If $y_n$ tends to $y$ and $A y_n$
tends to $w$, continuity of $f(z,\cdot)$ gives $w=A y$. The closed
graph theorem gives boundedness of $A$.

For chamber operators `T` on a Levi space $a$, `Operators.sum` is the
finite weighted sum of operators on a coarser space $U$. It selects the
same extending chamber and uses the same extended parameter as
`GMFamily.inducedFamily`. The lemma `inner_sum_eq` identifies its matrix
coefficients with the corresponding scalar weighted sums.
`Operators.exists_induced` applies the weak limit construction to these
sums along the regular directions in $U$.

`Operators.induced` selects a bounded operator representing the scalar
values and defaults to zero when none exists. `inner_induced` proves the
matrix coefficient formula for a root set, a Levi space $a$, an
intermediate Levi space $U$ and a family satisfying `IsFamily` for
every pair of vectors. These hypotheses ensure existence. The conclusion
concerns weak operator limits and gives no uniform bound in other
spectral parameters.
