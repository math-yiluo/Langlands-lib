# The whole group as a twisted Levi

`Langlands.TraceFormula.Local.fullSemisimpleJ` specializes the integral
of `Equisingular` to \(M=P=G\) over a nonarchimedean local field of
characteristic zero. Its inputs include a connected reductive group,
an automorphism \(\theta\) of finite geometric outer order, a compact open
subgroup \(K\) of \(G(F)\), a `SemisimpleModel` at a rational point \(p\)
of the chart \(G(F)\theta\), an `OrbitMeasure` on the neutral quotient,
a character and a Schwartz–Bruhat test function. The identity automorphism
uses the same construction.

## The coordinates

* `fullChart` uses the given topological twisted space on both sides.
  The two embeddings are the identity. The unipotent group on points
  is the bottom subgroup, so the product embedding projects away a
  singleton. Its automorphism is the identity and the modulus root is
  one. The chart takes Haar measures on the trivial subgroup and \(K\).
  These auxiliary measures do not enter the integral.
* `fullLevi` supplies the underlying group schemes. The two inclusions
  are identities, the radical is `kernelUnit G` and the origin is one.
  `GroupScheme.Rational.IdentityParabolic` gives the parabolic, rational
  Levi, geometric radical and product isomorphism properties. Every
  point of the radical maps to one. The automorphism on the trivial
  group scheme intertwines its inclusion with every twisted adjoint
  action.
* `fullParabolicHeights` uses one chart, the factorization
  \(g=g\cdot1\cdot1\), and the zero projection to \(\mathbb R^{\varnothing}\),
  represented by `Fin 0 → ℝ`. The height is zero. In `fullSemisimpleJ`
  the connected centralizer factors through the Levi by its own inclusion,
  and the height measure is the empty product of Lebesgue measures
  (`Measure.pi_empty_univ` gives total mass one).

This is an internal construction from the identity parabolic and the
definition `ParabolicHeights.semisimpleJ`. In particular the formula uses
the square root discriminant and the neutral quotient, with no component
factor. Convergence and identification with an unweighted integral require
the separate rank-zero result of `SemisimpleJStatement` and its continuity
and measure assumptions. The definition uses the total Bochner integral.
