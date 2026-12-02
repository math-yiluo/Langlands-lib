# Transport of archimedean components to `GL_n(F ⊗ ℝ)`

Module `Langlands.TraceFormula.ArchimedeanComponentTransport`.

## Setting

`F` is a number field, `GL_n(F ⊗ ℝ) = InfiniteAdelicGL F n`, `G` is a topological group and
`e : G ≃ₜ* GL_n(F ⊗ ℝ)` an isomorphism of topological groups. `σ : G →* (H →L[ℂ] H)` is a
representation of `G` by bounded operators on a complex Hilbert space `H`.

## Statements

* `ArchimedeanUnitary.transport e σ`: the representation `g ↦ σ (e⁻¹ g)` of `GL_n(F ⊗ ℝ)`
  (`transport_apply`).
* `isIrreducibleUnitaryRepresentation_transport`: if `σ` is jointly continuous
  (`Archimedean.IsContinuousRepresentation`), norm preserving and topologically irreducible
  (`Archimedean.IsTopologicallyIrreducible`), then `transport e σ` is an irreducible unitary
  representation (`IsIrreducibleUnitaryRepresentation`).
* `integrable_smoothCompactKernel_comp`: for a smooth compactly supported test function `f` on
  `GL_n(F ⊗ ℝ)` and a measure `μ` on `G` finite on compact sets, `f ∘ e` is `μ`-integrable.
* `isIntegratedOperator_transport`: for norm-preserving `σ` with almost everywhere strongly
  measurable orbit maps, the operator
  `Analysis.integratedIsometricAction μ σ (f ∘ e)`, `x ↦ ∫ f(e g) σ(g) x dμ(g)`, is the
  integrated operator (`IsIntegratedOperator`) of `transport e σ` at `f` for the image measure
  `μ.map e`.
* `unitarilyEquivalent_transport_iff`: `transport e σ` and `transport e τ` are unitarily
  equivalent (`UnitarilyEquivalent`) if and only if some surjective linear isometry intertwines
  `σ` and `τ`.

## Proofs

Continuity of `(g, x) ↦ σ (e⁻¹ g) x` is continuity of the action of `σ` composed with the
continuous map `e⁻¹ × id`; a norm-preserving linear map preserves inner products
(`LinearMap.norm_map_iff_inner_map_map`); a subspace invariant under `transport e σ` is
invariant under `σ` since `σ g = transport e σ (e g)`. The pulled-back test function is
continuous with compact support, because `e` is a homeomorphism, hence integrable. The formula
for the integrated operator is the change of variables `MeasureTheory.integral_map_equiv` along
the measurable equivalence underlying `e`. The equivalence of the two notions of unitary
equivalence substitutes `e g`, respectively `e⁻¹ g`.

## Origin

The archimedean component of an automorphic representation of a group `G` whose archimedean
points are identified with `GL_n(F ⊗ ℝ)` (the group `GL_n` itself, or the units of a central
simple algebra split at the archimedean places, as in Deligne–Kazhdan–Vignéras, *Représentations
des algèbres centrales simples p-adiques*, §B.1) is a unitary representation of `G(F ⊗ ℝ)`.
The Library states separation of archimedean characters for representations of
`InfiniteAdelicGL F n` (`ArchimedeanUnitaryCharacterSeparationStatement`); this module is the
bookkeeping that brings archimedean components into that form.
