import Langlands.TraceFormula.CyclicInductionUniquePlaceTensorMatching
import Langlands.TraceFormula.RegularMatchedFiniteTensor

/-! # The finite tensor test at a unique upper place -/

noncomputable section

open IsDedekindDomain MeasureTheory Topology
open Langlands.BaseChange Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.HarmonicAnalysis
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (v : Langlands.Global.FinitePlace K) (w : FinitePlacesAbove L v) (hw : ∀ q, q = w)

set_option hygiene false in local notation "Fᵥ" => v.adicCompletion K
set_option hygiene false in local notation "Eᵥ" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in local notation "E𝓌" => w.1.adicCompletion L
set_option hygiene false in local notation "W" => FinitePlacesAbove L v

private local instance : Algebra Fᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance : ValuativeRel Fᵥ := FiniteCompletion.valuativeRel v
private local instance : IsNonarchimedeanLocalField Fᵥ := FiniteCompletion.isNonarchimedeanLocalField v
private local instance : w.1.asIdeal.LiesOver v.asIdeal := w.2

/-- The finite component of the unitary Hecke character is continuous as a circle-valued map. -/
theorem continuous_cyclicInductionPlaceCharacter_finite (χ : HeckeCharacter K) (hχ : χ.IsUnitary) :
    Continuous (cyclicInductionPlaceCharacter χ hχ (.inr v)) := by
  have h : Continuous (fun x : Fᵥˣ => (χ.finiteComponent v x : ℂ)) :=
    Units.continuous_val.comp (χ.finiteComponent v).continuous
  exact h.subtype_mk _

/-- The finite-place specialization has the same sign under the completed automorphism. -/
theorem uniquePlaceCompletion_transferScalar [IsGalois K L] (σ : L ≃ₐ[K] L) (n d : ℕ) (e₀ : L)
    (hNZ : e₀ ≠ 0) (hSign : σ e₀ = (-1) ^ (n * (d - 1)) * e₀) :
    algebraMap L E𝓌 e₀ ≠ 0 ∧ uniquePlaceCompletionAutEquiv w hw σ (algebraMap L E𝓌 e₀) =
      (-1) ^ (n * (d - 1)) * algebraMap L E𝓌 e₀ := by
  refine ⟨(map_ne_zero _).mpr hNZ, ?_⟩
  rw [uniquePlaceCompletionAutEquiv_algebraMap, hSign, map_mul, map_pow, map_neg, map_one]

variable [FiniteDimensional K L] [IsGalois K L] {d n : ℕ}
  (b : Module.Basis (Fin d) K L) (σ : L ≃ₐ[K] L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary) (e₀ : L)

/-- A field-level matched test at the unique upper place gives the matching test in the
finite tensor, with the original upper test at that place and the normalized finite Haar
measures. -/
def CyclicInductionSinglePlaceFiniteTestsStatement : Prop :=
  ∀ (φ : SchwartzBruhat (GeneralLinear (n * d) Fᵥ))
    (f : SchwartzBruhat (GeneralLinear n E𝓌)),
    AreKappaMatching (inductionBasisAtUniquePlace w hw b)
      (cyclicInductionPlaceCharacter χ hχ (.inr v)) (uniquePlaceCompletionAutEquiv w hw σ)
      (algebraMap L E𝓌 e₀) (finiteIntegralHaar K (n * d) v) (finiteIntegralHaar L n w.1) φ f →
    ∃ a : ∀ q : W, SchwartzBruhat (FiniteLocalGL L n q.1),
      a w = f ∧
      (∀ x, finiteWeilProductTest K L n v a x = f (finiteTensorUniqueMatrixEquiv v w hw n x)) ∧
      AreWeightedTransferMatching (algebraRestrictionEmbedding
        (show Module.Basis (Fin d) Fᵥ Eᵥ from b.baseChange Fᵥ) n)
        ((cyclicInductionPlaceCharacter χ hχ (.inr v)).comp GeneralLinear.determinant)
        (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)) (finiteIntegralHaar K (n * d) v)
        (finiteWeilProductHaar K L n v) φ (finiteWeilProductTest K L n v a)

set_option maxHeartbeats 2200000 in
theorem cyclicInductionSinglePlaceFiniteTests :
    CyclicInductionSinglePlaceFiniteTestsStatement (n := n) v w hw b σ χ hχ e₀ := by
  classical
  intro φ f hMatch
  let : Unique W := ⟨⟨w⟩, hw⟩
  let a (q : W) : SchwartzBruhat (FiniteLocalGL L n q.1) := (hw q).symm ▸ f
  have ha : a w = f := by simp only [a]
  have hProduct (x : GeneralLinear n Eᵥ) :
      finiteWeilProductTest K L n v a x = f (finiteTensorUniqueMatrixEquiv v w hw n x) := by
    change (∏ q, a q (finiteTensorGLCoordinates K L v n x q)) = _
    rw [Fintype.prod_unique]
    change a w (finiteTensorGLCoordinates K L v n x w) = _
    rw [ha, finiteTensorUniqueMatrixEquiv_apply]
  refine ⟨a, ha, hProduct, ?_⟩
  have ht := cyclicInductionUniquePlaceTensorMatching v w hw b σ χ hχ e₀
    (finiteIntegralHaar K (n * d) v) (finiteIntegralHaar L n w.1) φ f hMatch
  have hm := finiteIntegralHaar_map_unique_symm v w hw n
  have hs : (finiteWeilProductTest K L n v a : GeneralLinear n Eᵥ → ℂ) =
      f ∘ finiteTensorUniqueMatrixEquiv v w hw n := funext hProduct
  rwa [hs, ← hm]

end Langlands.TraceFormula
