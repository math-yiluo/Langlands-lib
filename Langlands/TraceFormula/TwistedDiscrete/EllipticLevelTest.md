# Elliptic powers in the topology of norm-one tests

Müller–Wakatsuki, *Absolute convergence of the spectral side of the twisted trace formula*, arXiv:2607.18870v3, §10 p. 14 and §11 pp. 15–16, control the tested factor by the $L^1$ norm of a differentiated test. `EllipticLevelTestStatement` isolates the differentiation step in the ordinary norm-one chart. It states the result without proof.

For real directions $Y_i$ set $\Delta f=f-\sum_i D_{Y_i}D_{Y_i}f$. Here `levelDerivative` takes right-invariant kernel derivatives on the pullback by the canonical norm-one projection, then restricts to the norm-one group. `levelDeltaNorm` is

$$p_r(f)=\int_{G(\mathbb A)^1}|\Delta^r f(x)|\,dx$$

for `Measure.haar`. At a compact open left level the statement requires that the power preserves `LevelTest` and that $p_r$ is nonnegative, continuous in `levelTopology`, subadditive and absolutely homogeneous. Closure of tests under addition and complex scaling is included. The application takes $r=2k$ and directions from the ambient Casimir basis.

`levelOperator` uses `ProperLevi.testOperator` for the restricted action, with a zero default outside the stated integrability and action conditions. For a strongly continuous isometric complex representation on a complete Hilbert space, the statement identifies its value on $\Delta^r f$ with the vector integral and bounds its norm by $p_r(f)$. If $y$ is a smooth coefficient row with elliptic eigenvalue $s$ for the projected directions `normOneTangent ∘ Y`, the required equation is

$$\langle y,\rho(\Delta^r f)v\rangle=s^r\langle y,\rho(f)v\rangle.$$

The convention is linearity in the second variable. This is a weak integration-by-parts statement for an arbitrary finite family of directions. Identification of the particular rows and their transported action is separate.
