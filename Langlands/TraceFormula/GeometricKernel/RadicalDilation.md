# Dilation and Haar measure on a dynamic radical

Let $G$ be a smooth affine group over a field $k$ of characteristic zero.
For a cocharacter $\chi$, put $U=U(\chi)$, the dynamic unipotent subgroup.
This module specializes the graded Haar argument of `GradedLaw` to the
natural coordinates of `RadicalCoordinates`.

For every $k$-algebra $A$, conjugation by $\chi(2)$ acts as
$x_i\mapsto 2^{d_i}x_i$ in the chart. The proof of `exists_scaling`
uses the unit of $A$ obtained from $2\in k^\times$. The identity character
has that value by `characterValue_eq_exponentValue`. On the positive weight
cut, `coord_act_of_isHomogeneous` raises the value to the power $d_i$.
The compatibility of the model action with group points then identifies
this calculation with conjugation in $G(A)$.

`law` transports multiplication in $U(A)$ to a `GradedLaw`. Indeed,
conjugation acts by group automorphisms and the chart is natural in $A$.
The same argument gives `dilationMap` for any natural family of self-maps
$F_A$ of $U(A)$ commuting with conjugation by $\chi$.

For a number field $k$, `measurePreserving` proves that $F_{\mathbb A_k}$
preserves every Haar measure if $F_k$ is surjective. The chart is a
homeomorphism on adelic points. It gives local compactness and intertwines
both multiplication and $F$ with the graded operations. Rational
surjectivity passes through the rational chart, so the conclusion follows
from `GradedLaw.measurePreserving`. The argument requires no homomorphism
hypothesis on $F$.
