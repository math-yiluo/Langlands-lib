# Continuity in the real test function topologies

`RealContinuityStatement` expresses continuity of the normalized constant
term of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.3.1, pp. 56–57 in the real manifold test spaces. The integral
is normalized as in Waldspurger, *La formule des traces locale tordue*,
§5.4, p. 125. See `Langlands.TraceFormula.Local.ConstantTerm.Basic`
for the formula and measure conventions. The topology assertion is an
analytic formulation using `Langlands.Analysis.ManifoldTestFunction` and
the topologies of `Langlands.Stabilization.Local.WeightedReal`.

## Orbit coordinates

Let `G` and `M` be Hausdorff, second countable, locally compact real Lie
groups modeled on finite-dimensional normed spaces `E` and `E'`. The
twisted spaces `X` and `Y` are Hausdorff. For a `LeviChart P`, suppose
the adjoint automorphisms at the points of the two twisted spaces are
smooth, as is `P.i`. Choose left Haar measures `dg`, `dm` and a continuous
character `χ` of `G`. For arbitrary origins `x₀` and `y₀`, use the
homeomorphisms `b(g) = g x₀` and `c(m) = m y₀` as global identifications
with the groups. In these coordinates a compactly supported smooth
function on `X` is represented by a manifold test `f` on `G`. Changing
the origin amounts to a smooth right translation. The same applies to `Y`.

There is a unique linear map over `ℂ` from the manifold tests on `G`
to those on `M` with the following pointwise formula and continuity
properties. For every `f` and `m` the value is

`(T f)(m) = P.constantTerm dg dm χ (f ∘ b⁻¹) (c(m))`.

In particular the input to the integral is the test on the twisted space.
The ordinary case uses `X = G`, `Y = M` with the usual actions and the
identity origins.

## Continuity

The map `T` is continuous from `testTopology E G` to `testTopology E' M`.
These are the locally convex topologies defined using extension by zero
from open chart tests. This states continuity directly for the spaces of
compact tests. It complements the fixed-support derivative estimates of
`ConstantTermSeminormStatement`. To pass from such estimates to this
formulation one needs control of the chart seminorms, including control
of supports.

For every smooth height `H : M → ℝⁿ`, composing `T` with
`includeCompactTest` gives a continuous map into the almost compact
space with `almostCompactTopology E' (Fin n → ℝ) H`. This topology is
induced by the family of maps `g ↦ (b ∘ H) g` for compactly supported
smooth height tests `b`. The continuity of the inclusion is also the
content of `WeightedReal.continuous_includeCompactTest`. This additional
conclusion concerns the output of the same compact-input map. No extension
to almost compact inputs is asserted.
