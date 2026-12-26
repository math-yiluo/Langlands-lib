# Proof of irreducibility and inequivalence in the packet

`RGroup.packet` proves `PacketStatement` from `RGroup.matrixUnits` and the
hypotheses of `IntertwiningBasis`. This is the algebra argument for the
constituents in Arthur, *On elliptic tempered characters*, Acta Math. 171
(1993), §2, pp. 85–88.

## Each label occurs

Write $D_a$ for the first diagonal matrix unit
`unitOp R a (firstCopy a) (firstCopy a)` and $V_a$ for its fixed space
`constituent R a`. The private lemmas `central_term`, `diagUnit_ne_zero`,
`space_ne_bot` and `invariant` carry out this section. Each summand indexed by $z\in Z$ in the unscaled Fourier sum for
$D_a$ is $1$. Indeed the diagonal entry is $\chi(z)$, cancelling the
scalar action $\chi(z)^{-1}$ of the cover. If $D_a$ vanished, its nonzero
scale factor could be removed. Splitting off the central terms would
then put $|Z|\,1$ in the span of the operators indexed by $E\setminus Z$,
contradicting independence. By idempotence the nonzero range of $D_a$ is
contained in $V_a$. The space is closed by its equalizer description and
invariant under $\rho$ by commutation with each summand of $D_a$.

## Operators between the subspaces

Apply the translation law for $R(g)D_b$, then left multiply by $D_a$.
The product laws leave only the first diagonal entry for $a=b$, and give
zero for $a\ne b$. By induction on the linear span of the $R(g)$, each
bounded self-intertwiner $A$ therefore satisfies
\[
 D_a A D_b=c D_b,\qquad c=0\text{ if }a\ne b.
\]
In particular $Ax=cx$ whenever $x\in V_b$ and $Ax\in V_a$. These are the
private lemmas `entry`, `corner` and `corner_action`.

For any nonzero closed invariant subspace $W\subset V_a$, the orthogonal
projection onto $W$ commutes with the action by `starProjection_map_comm`.
It acts by a scalar on $V_a$. It fixes a nonzero vector in $W$, so the
scalar is $1$ and $W=V_a$. This proves irreducibility
(`irreducible_space`; the isometry hypothesis on $\rho$ makes the
projection commute). Choose a unit vector in each $V_a$ by normalizing a
nonzero vector (`unit_vector`).

If two classes were equal, their models would be related by a unitary
intertwiner $e:V_a\to V_b$. Extend it to the ambient space by composing
with orthogonal projection onto $V_a$ and inclusion from $V_b$. The
extension commutes with $\rho$, so for distinct labels it vanishes on
$V_a$. This contradicts preservation of the norm of the chosen unit
vector (`classes_injective`). Finally, the scalar action of a subgroup restricts to each $V_a$
and passes to the corresponding class by `UnitaryClass.ofModel_hasCharacter`.
