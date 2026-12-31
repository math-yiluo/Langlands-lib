import Langlands.Global.LeftCosetFundamentalDomain
import Mathlib.GroupTheory.Index

/-! # Integration for a central quotient with compatible strips -/

open MeasureTheory Set
open scoped ENNReal

namespace Langlands.Stabilization.TwistedElliptic

/-- A strip covolume comparison implies the integral formula, allowing the
image to miss both rational points and entire rational orbits. -/
def CentralStripIntegrationStatement : Prop :=
  ∀ {K B H : Type*} [Group K] [Group B] [Group H]
    [MeasurableSpace K] [MeasurableMul K] [MeasurableSpace B] [MeasurableMul₂ B]
    [MeasurableInv B] [MeasurableSpace H] [MeasurableMul H]
    [TopologicalSpace B] [T2Space B] [BorelSpace B] [SecondCountableTopology B]
    [SigmaCompactSpace B] [TopologicalSpace H] [T2Space H] [BorelSpace H]
    (j : K →* B) (p : B →* H) [p.range.Normal]
    (Δ : Subgroup K) (Γ : Subgroup B) (Λ : Subgroup H)
    [Countable Δ] [Countable Γ] [Countable Λ]
    (κ : Measure K) (μ : Measure B) (ν : Measure H)
    [SFinite κ] [SFinite μ] [SFinite ν] [κ.IsMulLeftInvariant] [κ.IsMulRightInvariant]
    [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant],
    Function.Injective j → Measurable j → Continuous p → j.range = p.ker →
    (∀ t b, j t * b = b * j t) → Δ.map j = Γ ⊓ p.ker → Γ.map p ≤ Λ →
    let U := Λ ⊔ p.range
    let E := (Γ.map p).relIndex (Λ ⊓ p.range)
    U.index ≠ 0 → E ≠ 0 →
    ∀ (S : Set K) (T Y : Set B) (R W : Set H) (c : ℝ≥0∞),
      IsFundamentalDomain Δ S κ → (∀ b, ∃! γ : Γ, (γ : B) * b ∈ T) →
      IsFundamentalDomain Λ R ν → MeasurableSet (T ∩ Y) → MeasurableSet W →
      (∀ (γ : Γ) b, (γ : B) * b ∈ Y ↔ b ∈ Y) →
      (∀ (l : Λ) h, (l : H) * h ∈ W ↔ h ∈ W) →
      (∀ q : H ⧸ U, ∃ r : H, (r : H ⧸ U) = q ∧ ∀ h, h * r ∈ W ↔ h ∈ W) →
      (∀ b, (∫⁻ t in S, Y.indicator (1 : B → ℝ≥0∞) (j t * b) ∂κ) = c * W.indicator 1 (p b)) →
      μ (T ∩ Y) ≠ 0 → μ (T ∩ Y) ≠ ∞ →
      U.index * μ (T ∩ Y) = E * c * ν (R ∩ W) →
      ∀ (f : B → ℝ≥0∞) (g : H → ℝ≥0∞), Measurable f →
        (∀ h, h ∉ range p → g h = 0) → (∀ b, g (p b) = ∫⁻ t, f (j t * b) ∂κ) →
        (∫⁻ h, g h ∂ν) = ∫⁻ b, f b ∂μ

end Langlands.Stabilization.TwistedElliptic
