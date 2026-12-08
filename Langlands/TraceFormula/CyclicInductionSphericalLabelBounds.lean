import Langlands.Automorphic.Unramified.CyclicInductionFibreSatakeLabels
import Langlands.TraceFormula.CyclicInductionGoodPlaceSphericalMatching
import Langlands.TraceFormula.InducedSphericalCharacters

/-! # Bounded adjoint-compatible spherical characters of cyclic induction -/

noncomputable section

open MeasureTheory IsDedekindDomain NumberField
open Langlands.Automorphic.Unramified Langlands.BaseChange Langlands.Correspondence
open Langlands.GeneralLinear Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.Unramified
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

universe u uI

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [FiniteDimensional K L]
  (v : Langlands.Global.FinitePlace K) {l m : ℕ}

set_option hygiene false in local notation "Fᵥ" => v.adicCompletion K
set_option hygiene false in local notation "Eᵥ" => LocalBaseChangeAlgebra K L (.inr v)
set_option hygiene false in local notation "W" => FinitePlacesAbove L v
set_option hygiene false in local notation "P" => CompletionPadic.padicField v
set_option hygiene false in local notation "r" => (m + 1) * l + m
set_option hygiene false in local notation "H" => SphericalHeckeAlgebra P r
set_option hygiene false in local notation "Upper" =>
  (∀ q : FinitePlacesAbove L v, SphericalHeckeAlgebra (CompletionPadic.padicField q.1) m)

private local instance : Algebra Fᵥ Eᵥ := LocalBaseChangeAlgebra.algebra K L (.inr v)
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _
private local instance {A : Type u} [CommRing A] [TopologicalSpace A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

variable (σ : L ≃ₐ[K] L) (b : Module.Basis (Fin (l + 1)) K L) (e₀ : L)
  (χ : HeckeCharacter K) (hχ : χ.IsUnitary)

set_option maxHeartbeats 3200000 in
/-- At a good place the induced spectra give adjoint-compatible spherical characters, with
uniform bounds inherited from the upper characters and a common matching family of tests. -/
def CyclicInductionSphericalLabelBoundsStatement : Prop :=
  IsCyclicAlgebra σ (l + 1) →
  (∀ q : W, q.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
  HasCyclicInductionSphericalMatchingAt (m := m) v σ b e₀ χ hχ →
  ∀ (I : Type uI) (S : I → SpectralSystem (Langlands.Global.FinitePlace L) (m + 1))
    (hq : ∀ i (q : W), q.1 ∉ (S i).exceptional)
    (t : I → W → Eigenvalues (m + 1))
    (η : ∀ (_ : I) (q : W), SphericalHeckeAlgebra (CompletionPadic.padicField q.1) m →ₐ[ℂ] ℂ),
    (∀ (i : I) (q : W), IsSatakeCharacter (CompletionPadic.padicField q.1) m (t i q) (η i q)) →
    (∀ (i : I) (q : W), (t i q).eulerPolynomial = (S i).eulerPolynomial q.1 (hq i q)) →
    (∀ (i : I) (q : W) (h : SphericalHeckeAlgebra (CompletionPadic.padicField q.1) m),
      η i q (star h) = starRingEnd ℂ (η i q h)) →
    (∀ (q : W) (h : SphericalHeckeAlgebra (CompletionPadic.padicField q.1) m),
      ∃ C : ℝ, ∀ i, ‖η i q h‖ ≤ C) →
    ∃ (s : I → Eigenvalues (r + 1)) (ω : I → H →ₐ[ℂ] ℂ),
      (∀ i, IsSatakeCharacter P r (s i) (ω i)) ∧
      (∀ i, (s i).eulerPolynomial = (S i).inducedEulerPolynomial v (hq i)) ∧
      (∀ i h, ω i (star h) = starRingEnd ℂ (ω i h)) ∧
      (∀ h : H, ∃ C : ℝ, ∀ i, ‖ω i h‖ ≤ C) ∧
      ∀ φ : H, ∃ u : Upper →₀ ℂ,
        AreWeightedTransferMatching (algebraRestrictionEmbedding
          (show Module.Basis (Fin (l + 1)) Fᵥ Eᵥ from b.baseChange Fᵥ) (m + 1))
          ((cyclicInductionPlaceCharacter χ hχ (.inr v)).comp GeneralLinear.determinant)
          (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inr v)) (finiteIntegralHaar K (r + 1) v)
          (finiteWeilProductHaar K L (m + 1) v) (finiteSphericalTest v r φ)
          (fun x => u.sum fun α z => z * ∏ q : W, α q (finiteTensorGLCoordinates K L v (m + 1) x q)) ∧
        ∀ i, ω i φ = u.sum fun α z => z * ∏ q : W, η i q (α q)

set_option maxHeartbeats 3200000 in
theorem cyclicInductionSphericalLabelBounds :
    CyclicInductionSphericalLabelBoundsStatement (m := m) v σ b e₀ χ hχ := by
  classical
  intro hcyc hRam hMatch I S hq t η hSat hEuler hStar hBound
  have hRank : r + 1 = (m + 1) * Module.finrank K L := by rw [hcyc.2.1]; rfl
  have hLabels (i : I) := SpectralSystem.cyclicInductionFibreSatakeLabels K L m r hRank
    (S i) v (hq i) hRam
  choose s ω hs hω using hLabels
  have hs' (i : I) : (s i).eulerPolynomial =
      ∏ q : W, Polynomial.expand ℂ (q.1.asIdeal.inertiaDeg (𝓞 K)) (t i q).eulerPolynomial := by
    rw [hs i]
    unfold SpectralSystem.inducedEulerPolynomial
    exact Finset.prod_congr rfl fun q _ => congrArg (Polynomial.expand ℂ _) (hEuler i q).symm
  have hStar' (i : I) : ∀ h, ω i (star h) = starRingEnd ℂ (ω i h) := by
    apply (isSatakeCharacter_adjoint_iff (hω i)).2
    exact conjReciprocalSpectrum_of_expandedEulerPolynomials
      (fun q => Ideal.inertiaDeg_pos q.1.asIdeal (𝓞 K))
      (fun q => (isSatakeCharacter_adjoint_iff (hSat i q)).1 (hStar i q)) (hs' i)
  have hTest (φ : H) := hMatch φ
  choose u hOrb hEval using hTest
  have hValue (φ : H) (i : I) : ω i φ = (u φ).sum fun α z => z * ∏ q : W, η i q (α q) :=
    hEval φ (s i) (t i) (ω i) (η i) (hω i) (hSat i) (hs' i)
  refine ⟨s, ω, hω, hs, hStar', ?_, fun φ => ⟨u φ, hOrb φ, hValue φ⟩⟩
  intro φ
  choose C hC using hBound
  refine ⟨(u φ).sum (fun α z => ‖z‖ * ∏ q : W, max 0 (C q (α q))), fun i => ?_⟩
  rw [hValue φ i]
  change ‖∑ α ∈ (u φ).support, u φ α * ∏ q : W, η i q (α q)‖ ≤ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [norm_mul, _root_.norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  gcongr with q _
  exact (hC q (α q) i).trans (le_max_right _ _)

end Langlands.TraceFormula
