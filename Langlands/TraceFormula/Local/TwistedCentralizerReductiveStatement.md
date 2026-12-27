# Neutral centralizers of twisted semisimple points

`TwistedCentralizerReductiveStatement` concerns a connected reductive group
\(G\) over a field of characteristic zero, an automorphism \(\theta\) of
finite geometric outer order, and a rational point \(s\) in the chart of
the twisted space. A `SemisimpleModel` supplies a geometric Borel pair
preserved by \(\operatorname{Int}(s)\theta\) and a smooth affine group
\(Z\) representing its fixed subgroup. The assertion is that the
composite \(Z^\circ\to Z\to G\) is a closed subgroup inclusion and
\(Z^\circ\) is connected reductive.

This is an internal geometric input for studying the unipotent factor
inside the semisimple centralizer in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, II.1.2, pp. 185–186.
Over the algebraic closure, `TwistedClassZariskiClosedStatement`
gives closedness on geometric points. The resulting closed orbit is an
affine homogeneous quotient, so `AffineHomogeneousQuotientReductiveStatement`
applies to its stabilizer. The conclusion concerns the neutral component
over the original field.
