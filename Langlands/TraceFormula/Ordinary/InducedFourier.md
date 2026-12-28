# Analytic dependence on relative unitary twists

The general-position description just after (3.12) in James Arthur, *A stable trace formula I. General expansions*, §3, p. 46, motivates a criterion for separating induction data on matching parameter spaces. This module derives the analytic hypothesis of `WeylInduction.separation_of_characters` from a Fourier integral representation.

For a measure $\mu$ on $X$, an amplitude $u:X\to\mathbb C$ and a measurable height $p:X\to E$ in a real inner product space, `heightIntegral` is
$$
  x\longmapsto \int_X u(a)\exp(i\langle x,p(a)\rangle)\,d\mu(a).
$$
The convention allows the height to include a sign or a factor of $2\pi$. Suppose $u$ is integrable and $\|p(a)\|\le R$ almost everywhere where $u(a)\ne0$. The integral is continuous by dominated convergence. To restrict to $x+ry$, absorb the phase at $x$ into $u$. The remaining factor has the form $\exp(r d(a))$ with $|d(a)|\le \|y\|R$ on the same set.

`differentiable_integral_exp` allows complex $r$ and any measurable $d$ satisfying the corresponding bound $B$. On the closed unit disk about $z$, the original integrand is bounded in norm by $|u(a)|\exp((|z|+1)B)$ and its derivative by the same expression times $B$ wherever $u(a)\ne 0$. This justifies differentiation under the integral. Restriction of the entire function to the real axis proves `analyticOnLines_heightIntegral`. For a continuous height the bound follows from compact support of the amplitude (`analyticOnLines_compact`).

`FourierCharacters` requires such a representation of the full multiset sum of tested constituent characters on each inducing axis, including exceptional points. The integration space, measure, amplitude and height may depend on the inducing datum and the test. `FourierCharacters.analytic` supplies the line analyticity, and `WeylInduction.separation_of_fourier` applies the separation theorem. The integral representation and the implication from equality of all tests on aligned families to Weyl conjugacy remain hypotheses.
