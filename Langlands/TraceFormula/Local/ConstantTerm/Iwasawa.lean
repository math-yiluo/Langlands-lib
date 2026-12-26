import Langlands.Analysis.Local.CompactFactorizationHaar

/-! # The measure on `U × K` deduced from the Iwasawa integration formula -/

noncomputable section

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal ENNReal

universe u v

/-- A parabolic subgroup `P = i(M) U` of a topological group `G` with Levi factor `M`, unipotent
radical `U`, and a compact subgroup `K` with `G = P K`. -/
structure IwasawaChart (G : Type u) [Group G] [TopologicalSpace G]
    (M : Type v) [Group M] [TopologicalSpace M] where
  i : M →ₜ* G
  U : Subgroup G
  K : Subgroup G
  closed : IsClosed (U : Set G)
  compact : IsCompact (K : Set G)
  normal : ∀ m : M, ∀ u ∈ U, i m * u * (i m)⁻¹ ∈ U
  levi : IsClosedEmbedding (fun q : M × U => i q.1 * q.2.val)
  factor : ∀ g : G, ∃ m : M, ∃ u ∈ U, ∃ k ∈ K, g = i m * u * k

namespace IwasawaChart

variable {G : Type u} [Group G] [TopologicalSpace G] {M : Type v} [Group M] [TopologicalSpace M]
  (C : IwasawaChart G M)

instance compactSpaceK : CompactSpace C.K := isCompact_iff_compactSpace.mp C.compact

instance locallyCompactSpaceU [LocallyCompactSpace G] : LocallyCompactSpace C.U :=
  C.closed.locallyCompactSpace

/-- The Iwasawa coordinates `(m, u, k) ↦ i(m) u k`. -/
def iwasawaMap (q : M × (C.U × C.K)) : G := C.i q.1 * q.2.1.val * q.2.2.val

variable [MeasurableSpace G] [MeasurableSpace M]

/-- The integration formula of Mœglin–Waldspurger I.3.1, p. 56:
`∫_G f(g) dg = ∫_{M × U × K} f(muk) dm dν(u, k)`. -/
def IsIwasawaMeasure (dg : Measure G) (dm : Measure M) (ν : Measure (C.U × C.K)) : Prop :=
  dg = (dm.prod ν).map C.iwasawaMap

variable [IsTopologicalGroup G]

/-- Products of a left Haar measure on `U` and a Haar measure on `K`. -/
def IsProductHaar (ν : Measure (C.U × C.K)) : Prop :=
  ∃ (du : Measure C.U) (_ : du.IsHaarMeasure) (dk : Measure C.K) (_ : dk.IsHaarMeasure),
    ν = du.prod dk

open Classical in
/-- The measure on `U × K` deduced from Haar measures on `G` and `M`: the product of Haar
measures for which the Iwasawa formula holds. It is zero when no such product exists. -/
def radicalMeasure (dg : Measure G) (dm : Measure M) : Measure (C.U × C.K) :=
  if h : ∃ ν, C.IsProductHaar ν ∧ C.IsIwasawaMeasure dg dm ν then h.choose else 0

end IwasawaChart

/-- Existence and uniqueness of the measure on `U × K` in the Iwasawa formula, and its scaling
under changes of the Haar measures on `G` and `M`. -/
def IwasawaMeasureStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {M : Type v} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (C : IwasawaChart G M) (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M)
    [dm.IsHaarMeasure],
    (C.IsProductHaar (C.radicalMeasure dg dm) ∧
      C.IsIwasawaMeasure dg dm (C.radicalMeasure dg dm)) ∧
    (∀ ν, C.IsProductHaar ν → C.IsIwasawaMeasure dg dm ν → ν = C.radicalMeasure dg dm) ∧
    ∀ a b : ℝ≥0, a ≠ 0 → b ≠ 0 →
      C.radicalMeasure (a • dg) (b • dm) = (a / b) • C.radicalMeasure dg dm

end Langlands.TraceFormula.Local.ConstantTerm
