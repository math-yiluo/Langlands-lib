# Spectral probability for a commutative operator algebra

`TraceDensity.exists_moment_spectrum` takes a unital star representation $T$ of
a commutative complex star algebra $A$ on a complex Hilbert space and a unit
vector $v$. It supplies a compact Hausdorff space $X$, a Borel probability
$\mu$ and star-preserving characters $\chi_x$ of $A$, continuous in $x$ at
each algebra element. For every $a$ one has

$$\int_X |\chi_x(a)|^2\,d\mu(x) = \operatorname{Re}\langle v,T(a^*a)v\rangle.$$

The proof takes the norm closure $S$ of the image algebra. Commutativity passes
to this closure, so Mathlib's `gelfandStarTransform` identifies $S$ with the
continuous complex functions on its character space. Evaluation after this
transform and the map from $A$ gives the required characters.

For the measure, `exists_square_measure` uses the inverse transform followed by
inclusion into the bounded operators. Evaluating its vector state and taking
the real part gives a real linear functional on real continuous functions.
A nonnegative function is the product of its continuous square root and the
adjoint of that root. Its image therefore has nonnegative vector state.
`Analysis.FiniteMeasureRepresentation.exists_measure_of_nonneg` gives a finite
measure. Applying its identity to squared moduli proves the integral formula,
and the constant function one gives mass one. This argument derives the
square moment identity without assuming a norm or completeness on $A$.
