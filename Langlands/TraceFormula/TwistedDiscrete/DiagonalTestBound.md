# Finite diagonal sums for trace-class tests

Fix a complex Hilbert space $H$, a predicate $P$ on its vectors, and a compact set $K$ in a real normed space. For each $y\in H$ let $D_y$ be a continuous complex linear functional on smooth complex tests supported in $K$. `HasTraceDiagonals P D` requires, for every test $f$, a trace-class operator $T_f$ on $H$ satisfying
$$
D_y(f)=\langle y,T_f y\rangle \quad(P(y)).
$$
For instance $P$ can restrict the identity to vectors fixed by a chosen level. There is no continuity assumption on the choice of $T_f$.

`sum_norm_diagonal_le` extends the range of a finite orthonormal family to a Hilbert basis. Absolute diagonal domination and basis independence of the trace norm bound the sum of absolute values over the family by the trace norm in any given basis.

`HasTraceDiagonals.bound` applies this inequality with $T_f$ to bound the seminorms $f\mapsto|\sum_i D_{e_i}(f)|$ pointwise for all finite orthonormal families satisfying $P$. The test space is Baire by `baireSpace_compactSmoothTests`. The supremum of these seminorms is continuous, hence bounded by a constant $C$ times a finite maximum of test seminorms. Reindexing by a finite ordinal gives the estimate for arbitrary finite index types in the lowest universe. In particular, if the derivatives through order $m$ are bounded by $B$ on $K$, the sum has absolute value at most $C B$, uniformly in the family.

`HasTraceDiagonals.polynomialBound` uses a further predicate $\mathrm{Low}(R,y)$. Suppose $c>0$ and $a\in\mathbb N$ are fixed. For each derivative order $m$, allow a choice of tests at $R\ge1$ with derivatives through $m$ bounded by $B R^b$ and
$$
R^a\operatorname{Re}D_y(f_R)\ge c
$$
for all unit vectors satisfying both predicates. Summing this inequality at the order supplied by the seminorm bound gives cardinality at most $(CB/c)R^{a+b}$ for any such orthonormal family.

This is a derived criterion for the low-energy count in spectral trace estimates such as Müller–Wakatsuki, Theorem 11.1, printed pp. 14–16. The proof combines `traceNormBounds` and `traceNormBasisIndependence` with uniform boundedness on a fixed support. Applications must provide the trace-class operators and detecting tests.
