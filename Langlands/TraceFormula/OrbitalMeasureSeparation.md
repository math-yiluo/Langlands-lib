# Extracting the coefficients of orbital measures

`HasSeparatingSets` asks for a measurable set of nonzero mass for each measure
on which all other measures vanish. For example, a family of nonzero measures
carried by pairwise disjoint measurable sets has this property.

Suppose $X$ is a second countable locally compact Hausdorff space with its
Borel measurable structure and $\mu_i$ are measures finite on compact sets
with `HasSeparatingSets`. If for every $f\in C_c(X,\mathbb C)$ the sum
$$
\sum_i c_i\int_X f\,d\mu_i
$$
converges unconditionally to zero, `HasSeparatingSets.eq_zero` gives $c_i=0$
for every index. The index type can be infinite.

This is a measure-theoretic way to separate the terms of a vanishing distribution.
For real coefficients the proof sums the measures weighted by the positive
parts of $c_i$ and of $-c_i$. To see that these two sums are finite on compact
sets, bound the mass on a compact set by the sum of absolute values of the
terms evaluated on a nonnegative compactly supported continuous cutoff equal
to one there. This sum is finite by unconditional convergence in the reals.
The resulting regular measures have equal integrals on real compactly supported
continuous functions, so they agree. On a separating set for index $i$, at
most one of the two measures can be nonzero. This forces $c_i=0$ even if the
original mass there was infinite. For complex coefficients, test first on
real-valued functions and take real and imaginary parts.

`HasSeparatingSets.eq_zero_of_maps` applies the result to integrals over
varying parameter spaces with nonzero measures and continuous maps into $X$.
It assumes the pushforwards are finite on compact sets. Pairwise disjoint
images give separating sets since the parameter spaces are assumed to be
σ-compact. This formulation is intended for orbit maps where closures of
different orbits may intersect. The vanishing identity for the tests remains
an input.
