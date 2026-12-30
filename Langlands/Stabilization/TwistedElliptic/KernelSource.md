# Lifting the remaining two-cocycle

Let $A\xrightarrow{f}B\to C$ be the complex of tori and $E/F$ a finite
Galois extension splitting $A$ and $B$. After the comparison in
`KernelTensor`, the remaining two-cochain has the form $a\otimes s$,
where $a$ is an idèle class two-cocycle and $s$ is a Galois-invariant
cocharacter of $A_E$ with $f_*s=0$. The conclusion of `lift_source` is
that the evaluation of this two-cochain is the first projection of a
cycle with adelic coefficients and trivial middle component.

## An exact lift after inflation

Choose a finite place and enlarge $E$ to a finite Galois field $L$ so
that the required local degree is divisible by $[E:F]$. The global Brauer
sequence calculation `relativeIdeleClassInflation_mem_range` supplies
an idèle cohomology class above the inflated class of $a$. In `lift_cocycle`,
the lemma `correct` makes this a lift of the specified cocycle. Take a
representative and a one-cochain witnessing that its projection and the
inflated cocycle differ by a coboundary. Lift that one-cochain pointwise
by surjectivity of the idèle class projection and subtract its differential
from the representative.

## Evaluation before taking classes

The map `point` transports an idèle to a unit in the tensor description
of the adeles and evaluates a cocharacter on that unit. Extend the
resulting point to geometric adeles. Semilinearity of cocharacter
evaluation gives equivariance for invariant cocharacters. Evaluation
commutes with $f$ and evaluation of the zero cocharacter is trivial.

The lemma `extend_invariant` shows that extending $s$ to $L$ preserves
invariance and the relation $f_*s=0$. Evaluating
the lifted cocycle on this cocharacter and inflating to the absolute
Galois group therefore gives an adelic two-cocycle with trivial image in
$B$. Local constancy follows from factorization through the finite Galois
group. Taking both other components to be the identity gives a total
cycle. Projection to classes and the tower identity `tensorValue_tower`
recover the original evaluated two-cochain over $E$.
