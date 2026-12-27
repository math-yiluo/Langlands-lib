import Langlands.Endoscopy.Weighted.RaoOrbit
import Langlands.Endoscopy.SimultaneousTransfer.OrbitProperCriterion

/-! # Twisted orbital finiteness from a relatively invariant measure -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.QuotientIntegration
open scoped ENNReal

namespace Langlands.TraceFormula.Local
open Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Weighted.Unramified

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

/-- A relatively invariant measure on a subgroup orbit gives local finiteness
on the ambient twisted orbit, provided conjugators over compact sets are bounded
modulo the subgroup. The quotient can use a finite-index part of the stabilizer. -/
def TwistedOrbitAveragingStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {Y : Type v} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    (C : TwistedSpace G Y), C.IsTopological → ∀ (p : Y) {Z : Subgroup G}
    (hle : Z ≤ C.centralizer p), Finite (LeftQuotient (Z.subgroupOf (C.centralizer p))) →
    ∀ {dg : Measure G} [dg.IsHaarMeasure] [dg.IsMulRightInvariant] (m : OrbitMeasure dg Z)
      (Q : Subgroup G) (hQ : IsClosed (Q : Set G)) (σ : Measure Y) [IsFiniteMeasureOnCompacts σ],
      σ ≠ 0 → (∀ᵐ y ∂σ, ∃ q : Q, C.conj q.val p = y) → OrbitCovariance C Q hQ σ →
      (∀ S : Set Y, IsCompact S → ∃ K : Set G, IsCompact K ∧
        ∀ g, C.conj g p ∈ S → ∃ q : Q, q.val⁻¹ * g ∈ K) →
      ∀ S : Set Y, IsCompact S → m.ν (cosetOrbit C p hle ⁻¹' S) ≠ ⊤

end Langlands.TraceFormula.Local
