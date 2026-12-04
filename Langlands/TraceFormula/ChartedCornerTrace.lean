import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.Representation.Hecke.CommutativeCornerFixedLine
import Langlands.Representation.Hecke.CornerGroupTransport
import Langlands.TraceFormula.RestrictedProductCornerTrace

/-! # Fixed lines and character traces in a common local chart -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.Hecke

variable {G H V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [AddCommGroup V] [Module ℂ V]
  (e : G ≃ₜ* H) (μ : Measure G) (ν : Measure H) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
  (he : MeasurePreserving e μ ν) (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (L : OpenSubgroup H) (hL : IsCompact (L : Set H)) (hKL : ∀ g : G, g ∈ K ↔ e g ∈ L)

include he hK hKL in
/-- A representation in a chart with commutative corner has at most a fixed line. -/
theorem finrank_fixedVectors_le_one_of_chart (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (hρi : ρ.IsIrreducible)
    (hcomm : ∀ f g : HeckeAlgebra.Corner ν L hL, f * g = g * f) :
    Module.finrank ℂ (fixedVectors ρ K.toSubgroup) ≤ 1 := by
  by_cases h₀ : fixedVectors ρ K.toSubgroup = ⊥
  · rw [h₀, finrank_bot]
    exact Nat.zero_le _
  · rw [finrank_fixedVectors_eq_one_of_corner_comm μ ρ hρ.1 K hK
      (corner_mul_comm_of_chart e μ ν he K hK L hL hKL hcomm) hρi (hρ.2 K) h₀]

end Langlands.Hecke

namespace Langlands.Character

open HarmonicAnalysis Hecke

variable {G H V W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [T2Space H] [LocallyCompactSpace H]
  [TotallyDisconnectedSpace H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (e : G ≃ₜ* H) (μ : Measure G) (ν : Measure H) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
  (he : MeasurePreserving e μ ν) (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)

include he in
/-- The character of a test pulled back to the source group is the character of the
original test for the representation transported through the chart. -/
theorem distribution_pullback_chart (f : SchwartzBruhat H) :
    distribution μ ρ hρ (TestFunction.pullback e.toHomeomorph f) =
      distribution ν (ρ.comp e.symm.toMonoidHom)
        (isAdmissible_comp_continuousMulEquiv ρ e.symm hρ) f := by
  have he' : MeasurePreserving e.symm ν μ := by
    refine ⟨e.symm.continuous.measurable, ?_⟩
    rw [← he.map_eq]
    exact MeasurableEquiv.map_map_symm e.symm.toHomeomorph.toMeasurableEquiv
  have h := BaseChange.distribution_comp_equiv e.symm ν ρ hρ
    (isAdmissible_comp_continuousMulEquiv ρ e.symm hρ) f
  have hmap : ν.map e.symm = μ := he'.map_eq
  subst μ
  exact h.symm

variable (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (L : OpenSubgroup H) (hL : IsCompact (L : Set H)) (hKL : ∀ g : G, g ∈ K ↔ e g ∈ L)
  (χ : HeckeAlgebra.Corner μ K hK →ₐ[ℂ] ℂ)

/-- In the chart, the corner character on a fixed line is obtained by composing the original
corner character with pullback of tests. -/
theorem distribution_cornerTest_comp_symm
    (hdim : Module.finrank ℂ (fixedVectors ρ K.toSubgroup) = 1)
    (hχ : ∀ a x, cornerAction μ ρ hρ.1 K hK a x = χ a • x)
    (a : HeckeAlgebra.Corner ν L hL) :
    distribution ν (ρ.comp e.symm.toMonoidHom)
      (isAdmissible_comp_continuousMulEquiv ρ e.symm hρ) (cornerTest ν L hL a) =
        χ (cornerCoordinateEquiv e μ ν K L hK hL (fun g => (hKL g).symm) he a) := by
  rw [← distribution_pullback_chart e μ ν he ρ hρ]
  exact distribution_cornerTest_eq_scalar μ K hK ρ hρ hdim
    (cornerCoordinateEquiv e μ ν K L hK hL (fun g => (hKL g).symm) he a) _ (hχ _)

end Langlands.Character
