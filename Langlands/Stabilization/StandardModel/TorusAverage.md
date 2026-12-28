# A finite average for a matrix polynomial

This is a polynomial construction for the central quotient in the sigma
identities. Given a torus chart and a polynomial $p$ in the entries of a
matrix and its inverse, `TorusAverage.invariant` constructs a polynomial $q$
invariant under left multiplication by the torus. Wherever $p$ is constant
on a torus orbit, $q$ takes that constant times a fixed positive integer $k$.

As $x$ varies, the functions $z\mapsto p(t_z x)$ of the torus coordinates
are Laurent polynomials. The separated expansion of a polynomial on a matrix
product shows that these functions span a finite-dimensional space.
`support` takes a finite generating set and bounds all its Laurent supports
by a single finite set of characters.

Choose a torsion point $w$ separating this set together with the trivial
character. For a positive $k$ with $w^k=1$, summing over $w^i$ for
$0\le i<k$ kills each nontrivial character by the geometric sum formula and
multiplies constants by $k$. Translation of the polynomial in matrix and
inverse coordinates implements this sum by a polynomial on the ambient group.
