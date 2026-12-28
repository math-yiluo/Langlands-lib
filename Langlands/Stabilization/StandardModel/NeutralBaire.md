# A countable criterion for algebraicity of the neutral component

`NeutralBaire.algebraic` gives a sufficient condition for the identity
component of an algebraic matrix group $G$ to be algebraic. Suppose
a countable family of polynomials in the matrix and inverse entries
is nonzero at the identity and every point of $G$ where all of them
are nonzero belongs to $G^\circ$.

Let $x$ satisfy the equations of $G^\circ$, so in particular $x\in G$.
For each polynomial $p$ in the family the function $z\mapsto p(xz)$
is nonzero somewhere on $G^\circ$. Otherwise $p(xz^{-1})$ vanishes
there, and substituting $z=x$ gives $p(1)=0$. The substitution is
valid by polynomiality in the two sets of entries, using the
determinant clearing argument in `LaurentImage.algebraic_of_equations`.

By `continuous` and polynomial density the nonvanishing loci of
$p(z)$ and $p(xz)$ are open and dense in
$G^\circ$ by continuity and `PolynomialDensity.dense_eval`. The
component is locally compact since it is closed in the complex general
linear group. Baire's theorem therefore gives $z$ with simultaneous
nonvanishing. The hypothesis puts $xz$ in $G^\circ$, hence also $x$.
The criterion itself leaves construction of the polynomial family open.
