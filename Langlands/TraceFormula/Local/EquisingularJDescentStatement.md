# Semisimple descent for twisted orbital mass

`EquisingularJDescentStatement` concerns one twisted Jordan decomposition
$z s$, with $s$ given by a semisimple model and $z$ unipotent in the rational
points of its neutral centralizer. The group is affine connected reductive
over a characteristic-zero nonarchimedean local field and the twist has
finite geometric outer order. Write $H$ for the full rational twisted
centralizer of $s$ and $Z$ for the rational points of the neutral twisted
centralizer of $z s$ provided by `PointCentralizer`.

The assertion includes $Z \le H$ and compact control of the semisimple part.
If the twisted conjugates $x^{-1}z s\theta(x)$ are restricted to a compact
set, the corresponding $x^{-1}s\theta(x)$ all lie in a compact set.
For an `OrbitMeasure` on $Z\backslash G(F)$ and any Haar measure on $H$,
the following conditions are equivalent.

* Every compact set has inverse image of finite quotient measure under the
  twisted orbit map of $z s$.
* For each compact $T\subset G(F)$ there is a nonnegative extended-real
  measurable function $b$ on $H$ of finite Haar integral such that
  $$\int_Z b(l y)\,dl\ \ge 1\qquad
  (y\in H,\ y^{-1}z y\in T).$$
  Here $dl$ is the subgroup measure supplied by `OrbitMeasure`.

This is an internal reduction of the orbital finiteness condition in
`EquisingularJConvergenceStatement`, motivated by the equisingular integral
of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.1–2, pp. 184–186. The semisimple factor can be recovered from
a matrix power of the twisted point by Jordan decomposition. Properness of
the semisimple orbit then gives compact representatives modulo $H$. Averaging
against a compact neighborhood relates the two integrability tests, so the
second condition needs no separate quotient measure on $Z\backslash H$.
The equivalence leaves the existence of the functions $b$ as an additional
problem.
