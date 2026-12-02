# The archimedean component of a summand as a representation of `GL_n(F ⊗ ℝ)`

Module `Langlands.TraceFormula.SummandArchimedeanComponent`.

## Setting

`F` is a number field, `G` a connected reductive group over `F`, and `P` an irreducible summand
of the canonical `L²([G])` with factorization data `D : SummandFactorization hG U hU μp μinf P`.
The archimedean component `D.σ` is a norm-preserving, continuous, topologically irreducible
representation of `G(F ⊗ ℝ) = InfiniteAdelicGroupPoints F G` on the Hilbert space `D.H`, and
`μinf` is a Haar measure on `G(F ⊗ ℝ)`. Let
`einf : G(F ⊗ ℝ) ≃ₜ* GL_n(F ⊗ ℝ) = InfiniteAdelicGL F n` be an isomorphism of topological
groups.

## Statements

* `SummandFactorization.archimedeanTransport D einf`: the representation `g ↦ D.σ (einf⁻¹ g)`
  of `GL_n(F ⊗ ℝ)` (`ArchimedeanUnitary.transport einf D.σ`).
* `SummandFactorization.isIrreducibleUnitaryRepresentation_archimedeanTransport`: it is an
  irreducible unitary representation (`ArchimedeanUnitary.IsIrreducibleUnitaryRepresentation`).
* `SummandFactorization.archimedeanOperator D einf f`, for a smooth compactly supported test
  function `f` on `GL_n(F ⊗ ℝ)` (`ArchimedeanGL.SmoothCompactKernel F n`): the operator
  `x ↦ ∫ f(einf g) D.σ(g) x dμinf(g)`, that is `Analysis.integratedIsometricAction` of `D.σ` at
  the integrable function `f ∘ einf`.
* `SummandFactorization.isIntegratedOperator_archimedeanOperator`: this operator is the
  integrated operator (`ArchimedeanUnitary.IsIntegratedOperator`) of
  `D.archimedeanTransport einf` at `f` for the image measure `μinf.map einf`.
* `SummandFactorization.isTraceClass_archimedeanOperator`: assuming
  `ArchimedeanUnitaryTraceClassStatement`, the operator `D.archimedeanOperator einf f` is of
  trace class.
* `SummandFactorization.unitarilyEquivalent_archimedeanTransport_refl`: the transported
  archimedean component is unitarily equivalent to itself (through the identity isometry of
  `D.H`).

## Proofs

The first three statements specialize `ArchimedeanUnitary.isIrreducibleUnitaryRepresentation_transport`,
`ArchimedeanUnitary.integrable_smoothCompactKernel_comp` and
`ArchimedeanUnitary.isIntegratedOperator_transport` to the fields `continuous_σ`, `norm_σ`,
`irreducible_σ` and `measurable_σ` of `D`. For the trace class property, the image measure
`μinf.map einf` is a Haar measure on `GL_n(F ⊗ ℝ)` (`ContinuousMulEquiv.isHaarMeasure_map`), so
`ArchimedeanUnitaryTraceClassStatement` gives a trace class operator `B` that is an integrated
operator of the transported representation at `f`. An integrated operator is determined by its
values `∫ f(g) σ(g) x d(μinf.map einf)(g)` on vectors, so `B = D.archimedeanOperator einf f`.

## Origin

In the comparison of the trace formulas of `GL_n` and of the unit group of a division algebra
(Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples p-adiques*, §B.1),
the archimedean components of the automorphic representations on both sides are compared as
representations of the common group `GL_n(F ⊗ ℝ)`. The trace class property is Harish-Chandra's
theorem, which the Library records as the statement `ArchimedeanUnitaryTraceClassStatement` for
`InfiniteAdelicGL F n`; this module brings the archimedean component of a summand into that
form.
