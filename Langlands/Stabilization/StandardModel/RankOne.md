# The exceptional rank-one calculation

Arthur, *The Endoscopic Classification of Representations*, §4.5,
pp. 207–209, (4.5.11)–(4.5.13) and the calculation following (4.5.13),
gives the two types of multiplicity group and computes the coefficient
for the doubled block. Mok, *Endoscopic Classification of Representations
of Quasi-Split Unitary Groups*, arXiv:1206.0882v5, §5.7, pp. 134–135,
(5.7.12)–(5.7.15), makes the same reduction. The nontrivial connected
factor before the central quotient is $\mathrm{Sp}_2=\mathrm{SL}_2$ or
$\mathrm{SO}_3$, with commuting signs. The signs can meet the fixed centre,
so one must use the character lattice of the torus **after** taking the
quotient.

`RankOneBlock G` is an internal matrix presentation of the part of this
description needed for the calculation. It applies directly to the group
of a `Barred` realization. Each component has a representative commuting
with the connected factor. A homomorphism from $\mathrm{SL}_2(\mathbf C)$
onto that factor has polynomial readouts
$$
 A=a^e,\quad D=d^e,\quad B=a^{e-1}b,\quad C=a^{e-1}c
$$
for a matrix with rows $(a,b),(c,d)$. On multiplying each image entry
by $A^m$ for a common natural number $m$, the result is polynomial in
these four functions. The cleared identity is required on all matrices.
These are coordinate hypotheses on the realization. The statement does
not assert that an arbitrary matrix presentation has been put in this form.

For $e=1$ the readouts are just the entries. For $e=2$ they are among
the quadratic coordinates of the quotient by $\{\pm 1\}$. For example,
the symmetric square supplies these four entries up to factors of two.
On $a\ne0$, one recovers $bc=BC/A$ and $ad=1+bc$, so every quadratic
monomial can be written using $A,D,B,C,A^{-1}$. Clearing one extra
power of $A$ extends such identities across $a=0$. This explains the
choice of coordinates for the adjoint factor.

`RankOneStatement` first asks for a Weyl enumeration over **each**
component. Its torus has rank one and one positive root. Of the two
Weyl elements, exactly one is regular, with root sign $-1$ and
$|\det(w-1)|=2$. The average equals `rankOneWeight` at the positive
root coordinate $3-e$ and equals $-1/4$. This part uses no comparison
theorem. The second assertion uses `SigmaStatement` (Arthur, §4.1,
pp. 167–169, Proposition 4.1.1 and (4.1.11), and Mok, §5.1,
pp. 100–101, Proposition 5.1.1). It gives the values of the chosen
`iPsi` and `ePsi` on every barred component, and says that every class
in the original parameter component group has an elliptic representative
in its barred component. The same calculation on the adjoint lattice is
included as a consequence of the matrix model.
