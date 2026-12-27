# The stabilizer of an inducing class in the relative Weyl quotient

Fix semistandard Weyl section comparison data, an index $t$ and a
representative $A$ in its unitary orbit. Write $M$ for the Levi of $t$.
The set `RGroup.WeylClasses` consists of relative Weyl elements carrying
$M$ to itself, modulo left multiplication by the relative Weyl subgroup
of $M$. A compact lift $n$ fixes the inducing class when pullback along
$x\mapsto n^{-1}xn$ gives a representation equivalent to $A$.

`RGroup.WeylStabilizerGroupStatement` says that two compact lifts of the
same class agree on whether they fix the inducing class. Given any choice
of a compact lift for every class, `RGroup.InducingStabilizer` is the
subtype of classes whose chosen lift fixes the inducing class. The
statement gives a group structure on this subtype satisfying
`RGroup.StabilizerMultiplication`. In this structure the identity is the
class of the identity normalizer element and the product of two classes
is represented by the product of their chosen lifts, in the same order.

This internal construction uses the literal Levi normalizer, conjugation
of smooth representations and the left Levi description of equality of
Weyl classes. It concerns the indexing group for self-intertwiners,
before quotienting by classes acting by scalars.
