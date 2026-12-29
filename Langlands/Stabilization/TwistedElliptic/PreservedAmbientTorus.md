# An ambient torus belonging to a preserved Borel pair

Let $F$ be a number field with a quasi-split chart $(G^*,\theta^*)$, and
let $q$ be a geometric point such that $\operatorname{Int}(q)\theta^*$
preserves a geometric Borel pair. Fix a stable model $i:I\hookrightarrow G^*$
at $q$ and an $F$-homomorphism $a:S\to I^\circ$ from an $F$-torus.

`PreservedAmbientTorusStatement` asserts the existence of a maximal
$F$-torus $T$ of $G^*$ through which $S\to I^\circ\to G^*$ factors over
$F$. Its geometric image is the torus of some Borel pair preserved by
$\operatorname{Int}(q)\theta^*$. In particular, the Borel subgroup in
this conclusion is only required over the algebraic closure.

This internal result concerns the torus choice in the elliptic
representative part of `EndoscopicPairStatement`. The formulation allows
$a$ to come from the simply connected cover of the derived group of
$I^\circ$. Admissibility in the chart uses preservation by $\theta^*$
itself and requires a further transport argument.
