import Langlands.Analysis.Local.ProductHaarNormalization
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.TraceFormula.TwistedOrbitalProduct

/-! # Product orbital integration with prescribed Haar measures -/

noncomputable section

namespace Langlands.TraceFormula

open MeasureTheory MeasureTheory.Measure
open Langlands.QuotientIntegration

universe u

variable {G₁ G₂ G : Type u} [Group G₁] [Group G₂] [Group G]
  [TopologicalSpace G₁] [TopologicalSpace G₂] [TopologicalSpace G]
  [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] [IsTopologicalGroup G]
  [T2Space G₁] [T2Space G₂] [T2Space G]
  [LocallyCompactSpace G₁] [LocallyCompactSpace G₂] [LocallyCompactSpace G]
  [SecondCountableTopology G₁] [SecondCountableTopology G₂] [SecondCountableTopology G]
  [MeasurableSpace G₁] [BorelSpace G₁] [MeasurableSpace G₂] [BorelSpace G₂]
  [MeasurableSpace G] [BorelSpace G]
  (D : G₁ × G₂ ≃ₜ* G)
  (θ₁ : G₁ →* G₁) (θ₂ : G₂ →* G₂) (θ : G →* G)
  (hθ : ∀ p, θ (D p) = D (θ₁ p.1, θ₂ p.2)) (δ : G)

local notation "C₁" => twistedCentralizer θ₁ (Prod.fst (D.symm δ))
local notation "C₂" => twistedCentralizer θ₂ (Prod.snd (D.symm δ))
local notation "C" => twistedCentralizer θ δ

include hθ in
omit [T2Space G] [SecondCountableTopology G] in
set_option maxHeartbeats 1000000 in
/-- Prescribed first-factor and full measures determine a compatible second-factor
quotient with the exact product formula. -/
theorem twistedOrbitalIntegral_product_of_prescribedHaar
    (h₁ : IsClosed (C₁ : Set G₁)) (h₂ : IsClosed (C₂ : Set G₂)) (hC : IsClosed (C : Set G))
    [MeasurableSpace (LeftQuotient C₁)] [BorelSpace (LeftQuotient C₁)]
    [MeasurableSpace (LeftQuotient C₂)] [BorelSpace (LeftQuotient C₂)]
    [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)]
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant]
    (μC₁ : Measure C₁) [μC₁.IsHaarMeasure] [μC₁.IsMulRightInvariant]
    (μC : Measure C) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    (ν₁ : Measure (LeftQuotient C₁)) (ν : Measure (LeftQuotient C))
    (hc₁ : IsCompatible C₁ μ₁ μC₁ ν₁) (hc : IsCompatible C μ μC ν) :
    ∃ ν₂ : Measure (LeftQuotient C₂), ∀ (f₁ : G₁ → ℂ) (f₂ : G₂ → ℂ),
      twistedOrbitalIntegral θ δ ν (fun x => f₁ (D.symm x).1 * f₂ (D.symm x).2) =
        twistedOrbitalIntegral θ₁ (D.symm δ).1 ν₁ f₁ *
          twistedOrbitalIntegral θ₂ (D.symm δ).2 ν₂ f₂ := by
  let : LocallyCompactSpace C₁ := h₁.locallyCompactSpace
  let : LocallyCompactSpace C₂ := h₂.locallyCompactSpace
  let : LocallyCompactSpace C := hC.locallyCompactSpace
  let : SecondCountableTopology C₁ := TopologicalSpace.Subtype.secondCountableTopology (C₁ : Set G₁)
  let : SecondCountableTopology C₂ := TopologicalSpace.Subtype.secondCountableTopology (C₂ : Set G₂)
  let : BorelSpace C₁ := Subtype.borelSpace (· ∈ C₁)
  let : BorelSpace C₂ := Subtype.borelSpace (· ∈ C₂)
  let : BorelSpace C := Subtype.borelSpace (· ∈ C)
  let E₀ := (prodSubgroupHomeomorph C₁ C₂).symm
  let E₁ := twistedCentralizerProductEquiv D θ₁ θ₂ θ hθ δ
  let E := E₀.trans E₁
  obtain ⟨μ₂, hμ₂, hμ₂reg, hμ₂right, hprod⟩ :=
    productHaarNormalization D μ₁ μ inferInstance inferInstance inferInstance
  let := hμ₂
  let := hμ₂reg
  let := hμ₂right
  obtain ⟨μC₂, hμC₂, hμC₂reg, hμC₂right, hCmap⟩ :=
    productHaarNormalization E μC₁ μC inferInstance inferInstance inferInstance
  let := hμC₂
  let := hμC₂reg
  let := hμC₂right
  obtain ⟨ν₂, hc₂⟩ := compatibleMeasureExists C₂ h₂ μ₂ μC₂
  obtain ⟨hcProd, hOrb⟩ :=
    twistedOrbitalProduct D θ₁ θ₂ θ hθ δ μ₁ μ₂ μC₁ μC₂ ν₁ ν₂ h₁ h₂ hc₁ hc₂
  have hCprod : twistedCentralizerProductMeasure D θ₁ θ₂ θ hθ δ μC₁ μC₂ = μC := by
    change Measure.map E₁ (Measure.map E₀ (μC₁.prod μC₂)) = μC
    have hm₀ : Measurable (⇑E₀) := E₀.continuous.measurable
    have hm₁ : Measurable (⇑E₁) := E₁.continuous.measurable
    rw [Measure.map_map hm₁ hm₀]
    exact hCmap
  clear hCmap
  subst μC μ
  rw [hc.unique hC hcProd]
  exact ⟨ν₂, hOrb⟩

end Langlands.TraceFormula
