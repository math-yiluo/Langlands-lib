# Paired characters and the two-place invariant quotient

`RGroup.PairedCharactersStatement` combines the finite character expansion
of `RGroupCharacters` with the Schwartz traces of
`Packet.HasSchwartzCharacters`. It concerns the R-group interpretation
in Arthur, *On elliptic tempered characters*, §4, p. 99 (4.3), and
*A stable trace formula III*, §6, pp. 74–76, (6.2) and the discussion
after (6.4).

## Evaluation of an invariant image

Write $a,b$ for irreducible labels of the finite cover $E$ with the
specified scalar character on $D$. For indices $i(a)$ and dual indices
$d(i(b))$, let $\Theta$ be a family of continuous linear functionals on
a test space $V$ indexed by pairs. `DiagonalEvaluation` asserts that if
$J(d(i(b)),i(a))$ is the $(i(a),d(i(b)))$ coordinate of an invariant
image $F$, then
$$
\sum_{b,a}\operatorname{tr} b(r)\operatorname{tr} a(r^{-1})
  J(d(i(b)),i(a))
 = \operatorname{virtualEval}_{\Theta}
     (\operatorname{diagonal}(i,d,r))(F).
$$
Here $J$ uses the dual first as in (4.3), while the diagonal has the dual
second as in the stable formula. This linear identity permits an arbitrary
invariant image, including a weighted image once its coordinates are known.
It requires no injectivity of the labels.

## Ordinary traces on two copies

Assume the packet has `HasSchwartzCharacters` for the chosen Haar measures
on $G$ and $Z$, a positive majorant $\Xi$ and a nonnegative height $\sigma$.
The group admits a compact open subgroup. `Packet.HasPairedCharacters`
provides continuous traces $L_r$ normalized on compact lifts by
$\operatorname{tr}(R(r)\pi(F))$, with $\pi(F)$ the integrated ambient
action. It supplies the contragredient on unitary classes and pointwise
conjugation $C$ of central tests. The constituent traces $\theta_a$ and
the traces $\psi_b$ of the contragredients are uniquely normalized on
compact lifts with characters $\zeta$ and $\zeta^{-1}$ respectively.
They satisfy $\psi_b(Cg)=\overline{\theta_b(g)}$.

The continuous pair coordinates on the whole product Schwartz space are
the iterated traces
$$
 T_{a,b}(F)=\theta_a\big(x\mapsto\psi_b(F(x,\cdot))\big).
$$
In particular $T_{a,b}(f\otimes Cg)=\theta_a(f)\overline{\theta_b(g)}$.
On the invariant quotient for the family $T$, evaluation on the diagonal
at the image of $f\otimes Cg$ gives $L_r(f)\overline{L_r(g)}$. Both
indices here use the original labels, since the second coordinate already
uses the contragredient. The value for every product test is unchanged
if the family is enlarged or reindexed in a way agreeing on the packet
pairs.

This is the ordinary product trace calculation and the finite expansion
rule for weighted images. The analytic verification of the coordinate
hypothesis for a particular normalized weighted character lies outside
this statement.
