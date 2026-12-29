# Integral differences on the root lattice

Let $P$ be a finite reduced root datum and let $\theta$ act on it as in `RootOrbit.Twist`. The twist preserves the signs defined by a regular cocharacter. In particular, it permutes the simple roots for the corresponding base. This module gives a lattice argument for lifting fixed torus points up to the center.

Suppose $x$ belongs to the integral span of the roots and pairs to zero with the sum of the coroots in each orbit. Write $n$ for the order of the permutation of the roots and form
$$
z=\sum_{k=0}^{n-1}\theta^k x.
$$
In `root_norm_eq_zero`, the root lattice is stable under each power of the twist, and $\theta^n$ is the identity on it since it fixes the generators. Thus $z$ belongs to the root lattice and is fixed. Each summand still pairs to zero with every coroot orbit sum, by invariance of the pairing. For $z$, the pairing with an orbit sum is the positive orbit length times the pairing with any one member. Thus $z$ pairs to zero with every coroot. The root form has value zero on $(z,z)$, which implies $z=0$ on the root span.

In `root_difference`, the simple roots give a linearly independent generating family for the integral root lattice. The lemma `span_difference` from `PairTateCoroot` for a permuted family turns the vanishing sum into $x=y-\theta y$ with $y$ in that lattice. Integrality here allows evaluation at fixed points even when their character values have finite order.
