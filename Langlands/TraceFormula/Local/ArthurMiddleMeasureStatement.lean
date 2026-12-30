import Langlands.Endoscopy.SimultaneousTransfer.Centralizer
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Compactly supported integration for the middle quotient -/

noncomputable section
set_option autoImplicit false

namespace Langlands.TraceFormula.Local

open MeasureTheory QuotientIntegration Endoscopy.SimultaneousTransfer
open scoped CompactlySupported ENNReal
attribute [local instance high] Endoscopy.TwistedSpace.quotientMeasurableSpace

universe u

/-- A cocompact semidirect product `P = H N` permits integration over
`H \ K` by integrating over `N` and a compactly supported density on `K`.
The two product formulas have the prescribed normalizations. -/
def ArthurMiddleMeasureStatement : Prop :=
  ∀ {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [LocallyCompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K] (H N P : Subgroup K),
    IsClosed (N : Set K) → IsClosed (P : Set K) → CompactSpace (LeftQuotient P) →
    (∀ (h : H) (n : N), h.val⁻¹ * n.val * h.val ∈ N) →
    ∀ e : H × N ≃ₜ P, (∀ q, (e q).val = q.1.val * q.2.val) →
    ∀ (dk : Measure K) [dk.IsHaarMeasure] (m : OrbitMeasure dk H)
      (dn : Measure N) [dn.IsHaarMeasure],
    ∃ b : C_c(K, ℝ), (∀ k, 0 ≤ b k) ∧
      let δ := dk.withDensity (fun k => ENNReal.ofReal (b k))
      IsFiniteMeasure δ ∧ (∀ᵐ k ∂δ, k ∈ tsupport b) ∧
      (m.dh.prod (dn.prod δ)).map
        (fun z : H × N × K => z.1.val * (z.2.1.val * z.2.2)) = dk ∧
      (dn.prod δ).map (fun z : N × K => leftQuotientMap H (z.1.val * z.2)) = m.ν

end Langlands.TraceFormula.Local
