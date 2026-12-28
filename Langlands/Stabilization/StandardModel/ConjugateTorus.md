# Transport of the Weyl average by conjugation

This module supplies the conjugacy invariance needed to regroup the centralizer
sums in the comparison of Arthur, *Unipotent Automorphic Representations:
Global Motivation*, §8. The proof works with the matrix realization of the
algebraic groups and the explicit charts of `BasedTorus`.

Suppose conjugation by $a$ takes $G$ onto $H$ and $T$ onto $U$. `chart`
composes the coordinates of $T$ with this isomorphism. Substitution in the
polynomials for the matrix entries proves regularity. The inverse uses the
polynomial expressions for the coordinates after multiplication on the left
by $a^{-1}$ and on the right by $a$. The adjoint map carries a nonzero root
vector to one with the same character in the new coordinates. Applying this
argument in both directions gives `root`. Pulling back a larger torus proves
maximality, so `base` can keep the chamber and positive roots unchanged.

For subsets carried onto one another, `fibre` conjugates the representatives
and keeps the Weyl matrices. Hence the averages agree for conjugate component
unions in reductive groups. In `section_average`, conjugation by $a\in G^0$
takes the full centralizer of a torsion element $s\in G$ onto the full
centralizer of $asa^{-1}$ and preserves $G^0r$ for $r\in G$. This identifies
the averages on their intersections with that component.
