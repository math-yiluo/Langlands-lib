# Contragredients on the unitary dual

The second factor in the paired character of Arthur, *A stable trace
formula III*, §6, uses contragredients on conjugated tests. This internal
statement gives the operation on `UnitaryClass` and its compatibility with
`CentralLift.project`. It uses the Hilbert space description of the
contragredient of a unitary representation. Indeed, the conjugate-linear
Riesz isometry $x\mapsto\langle x,\cdot\rangle$ carries the unitary action
to the inverse transpose action on the continuous complex-linear dual,
since $\langle\pi(g)x,y\rangle=\langle x,\pi(g^{-1})y\rangle$.

`UnitaryClass.IsContragredient` means that an antiunitary equivalence of
the irreducible spaces intertwines the two actions. It concerns the
irreducible subspaces of the chosen models and imposes no requirement on
the pointing vectors. `UnitaryClass.ContragredientStatement` asserts that
this relation on classes is the graph of an involution $\pi\mapsto\pi^\vee$.
For any subgroup $Z$ and unitary character $\zeta$, the scalar action
$\zeta$ on $\pi$ is equivalent to the scalar action $\zeta^{-1}$ on
$\pi^\vee$.

For a second countable group with its Borel measurable space, a measure
$\mu$ finite on compact sets and $F$ continuous of compact support,
$\pi(F)$ is trace class exactly when $\pi^\vee(\overline F)$ is, and in
this case
$$
  \operatorname{tr}\pi^\vee(\overline F)
   = \overline{\operatorname{tr}\pi(F)}.
$$
Here `star F` is pointwise complex conjugation, with the same argument of
$F$ and the same measure on the group. The identity is the integrated
version of antiunitary intertwining, using the trace law for
`conjugateHilbertOperator`. Central projection satisfies
$P_{\zeta^{-1}}(\overline F)=\overline{P_\zeta F}$ for the same subgroup
measure on both sides, by conjugation under the integral.
