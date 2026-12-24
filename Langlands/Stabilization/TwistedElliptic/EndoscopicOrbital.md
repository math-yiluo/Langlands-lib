# The stable integral on the endoscopic central form

Labesse, *Stable twisted trace formula* (2004), §§IV.3, V.2 and V.4, uses a central form $H$ of $H^*\rtimes 1$. This module expresses the stable orbital integral $O^1_\gamma$ on that form using the twisted orbital integral of V.2. It uses the setting of V.4 without auxiliary central extensions.

## Descent and functions

Write $z_\sigma$ for the central twist in `EndoscopicSpace`. `APoints` consists of $y\in H^*(\bar F\otimes_F\mathbb A_F)$ with $\sigma(y)=y z_\sigma$, where the last factor is included diagonally. `diagonalPoint` uses centrality to deduce this right-hand convention from the left-hand convention for a rational point. The chart at $y$ sends $g$ to $g y$. Functions are defined on the descended set itself. `TestFunction` tests smoothness and compact support in each adelic chart, even when a rational origin is unavailable. `average` integrates the left translates by the positive split centre of $H^*$. The multiplication rule for charts proves `pull_average`.

## Rational chart and measure

`Origin` at $p\in H(F)$ requires a ground-field automorphism $\varphi$ with geometric action $x\mapsto p x p^{-1}$, ellipticity of $1$ in this twisted chart and the split regularity condition. In the chart $g\mapsto g p$, conjugation of $p$ by $x$ has coordinate $x^{-1}\varphi(x)$. `OrbitalData` uses the resolution and homogeneous Tamagawa measure at $1$. `orbital` applies `Kappa.orbital` with character $1$ to the pullback of the function. In particular this retains the local signs in the definition of `Kappa.weight`. Under `KappaOrbitalStatement`, `good` applies the convergence result to the test in this chart.

## Comparisons

`EndoscopicOrbitalStatement` asks for bijectivity of all adelic charts, existence of an elliptic origin at each point linked to the conorm of an elliptic admissible triple, and invariance of these integrals under stable conjugacy for any of the indicated choices of chart and measure. The last assertion covers both the original test and the average for a normalized split measure, including convergence for the average. These are the geometric and measure properties involved in summing over stable classes in V.4. With this assertion and `HomogeneousMeasureStatement`, `stableData_exists` constructs orbital data at a representative of every relevant stable class. An empty class set requires no rational origin.
