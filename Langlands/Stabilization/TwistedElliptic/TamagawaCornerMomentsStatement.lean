import Langlands.Stabilization.TwistedElliptic.TamagawaHeckePowers
import Langlands.Representation.Hecke.UnimodularStar
import Mathlib.RingTheory.FiniteType

/-! # A criterion for diffuse Laurent moments on a compact open corner -/

noncomputable section

open MeasureTheory Langlands.Hecke.HeckeAlgebra

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

universe u

/-- The identity square norm and character criterion for Laurent moments. -/
def CornerLaurentMomentsStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] [μ.IsInvInvariant] (K : OpenSubgroup G) (hK : IsCompact (K : Set G)),
    μ (K : Set G) = 1 →
    (∀ a b : Corner μ K hK, a * b = b * a) → Algebra.FiniteType ℂ (Corner μ K hK) →
    (∀ (ψ : Corner μ K hK →ₐ[ℂ] ℂ) (C : ℝ),
      ∃ f : Corner μ K hK, C * ((star f * f) 1).re < ‖ψ f‖ ^ 2) →
    ∃ b : Corner μ K hK, (∫ g, ‖b g‖ ∂μ) ≤ 1 ∧
      HasLaurentMoments (fun k => (((star b * b) ^ k) 1).re)

end Langlands.Stabilization.TwistedElliptic.TraceDensity
