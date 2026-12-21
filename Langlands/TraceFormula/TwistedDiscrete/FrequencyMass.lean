import Langlands.TraceFormula.TwistedDiscrete.SpectralRows
import Langlands.TraceFormula.TwistedDiscrete.SmoothHeightLift

/-! # A common integrable majorant for adelic frequency operators -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula.L2Factorization

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi

universe u v w
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
local notation "H" => AdelicGroupPoints F G
local notation "μ" => (Measure.haar : Measure H)
variable {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  [MeasurableSpace A] [BorelSpace A]

namespace Slice

variable {B : Datum hG A} (S : Slice B) {f : AdelicGroupPoints F G → ℂ}
  (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))

/-- The fibre integral of the absolute partial Fourier transform. The
normalizing determinant is already included in the split test. -/
def frequencyMass (f : H → ℂ) (p : A) : ℝ :=
  ∫ g, ‖heightFourier (B.splitTest f) p g‖ ∂S.measure

theorem frequencyMass_nonneg (f : H → ℂ) (p : A) : 0 ≤ S.frequencyMass f p :=
  integral_nonneg fun _ => norm_nonneg _

theorem integrable_frequencyMass (hr : S.FourierRegular f) : Integrable (S.frequencyMass f) :=
  hr.1.norm.integral_prod_right

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E}
  (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
  (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
  (hz : ∀ x y, ρ (B.lift x) y = y)

include hz in
/-- A bound uniform over all isometric representations trivial on the lifted heights. -/
theorem integrated_le_frequencyMass (p : A) (y : E) :
    ‖integratedOperator μ hρ hm (B.test f p) (B.integrable_test hf p) y‖ ≤
      S.frequencyMass f p * ‖y‖ := by
  rw [S.integrated_eq hm hz hρ hf, heightTwistedOperator_apply]
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_smul, hρ, integral_mul_const, frequencyMass, le_refl]

variable {J : Type*} (W : J → Submodule ℂ E) [∀ j, CompleteSpace (W j)] (U : E ≃ₗᵢ[ℂ] E)

/-- The compression of the twisted action at frequency `p`, on the space
specified by `W j`. -/
def compressedTest (B : Datum hG A) (j : J) (p : A) : W j →L[ℂ] W j :=
  summandCompression (W j)
    (integratedOperator μ hρ hm (B.test f p) (B.integrable_test hf p) ∘L
      U.toContinuousLinearEquiv.toContinuousLinearMap)

include hz in
theorem compressedTest_le_frequencyMass (j : J) (p : A) (x : W j) :
    ‖compressedTest (B := B) hf hρ hm W U j p x‖ ≤ S.frequencyMass f p * ‖x‖ := by
  refine ((W j).norm_orthogonalProjectionOnto_apply_le _).trans ?_
  change ‖integratedOperator μ hρ hm (B.test f p) (B.integrable_test hf p) (U (x : E))‖ ≤ _
  simpa only [U.norm_map, Submodule.norm_coe] using
    S.integrated_le_frequencyMass hf hρ hm hz p (U (x : E))

include hz in
theorem integrable_diagonal (hr : S.FourierRegular f) (j : J) (y : W j) :
    Integrable (fun p => inner ℂ y (compressedTest (B := B) hf hρ hm W U j p y)) := by
  have hw := integrable_weight_smul_heightTwistedOperator S.measure hρ (S.orbit hm hz)
    (S.integrable_splitTest hf) hr.1 (fun _ => (1 : ℂ)) continuous_const (fun _ => norm_one)
    (U (y : E))
  simp only [one_smul] at hw
  simp only [compressedTest, inner_summandCompression, ContinuousLinearMap.comp_apply,
    S.integrated_eq hm hz hρ hf]
  exact hw.const_inner (y : E)

include hz in
/-- A row comparison with one auxiliary test suffices. Spectral weights
may vanish on the orthogonal complement of active finite or compact types. -/
theorem traceNormEstimate_of_rows (hr : S.FourierRegular f)
    (R : SpectralRows (fun j => ↥(W j))) {k : H → ℂ} (hk : Integrable k μ)
    (hkr : S.FourierRegular k)
    (hrow : ∀ j i p (x : W j),
      ‖inner ℂ (R.basis j i) (compressedTest (B := B) hf hρ hm W U j p x)‖ ≤
        R.weight j i * ‖inner ℂ (R.basis j i) (compressedTest (B := B) hk hρ hm W U j p x)‖) :
    TraceNormEstimate (compressedTest (B := B) hf hρ hm W U) := by
  apply R.traceNormEstimate (fun j i =>
    (S.integrable_diagonal hf hρ hm hz W U hr j (R.basis j i)).aestronglyMeasurable)
    (S.frequencyMass_nonneg k) (S.integrable_frequencyMass hkr)
  intro j i p x
  rw [mul_assoc]
  refine (hrow j i p x).trans (mul_le_mul_of_nonneg_left ?_ (R.nonneg j i))
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(R.basis j).orthonormal.norm_eq_one, one_mul]
  exact S.compressedTest_le_frequencyMass hk hρ hm hz W U j p x

end Slice
/-- Row by row comparison with an auxiliary family of operators. -/
def SpectralRows.Comparison {J : Type*} {E : J → Type v} [∀ j, NormedAddCommGroup (E j)]
    [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)] (R : SpectralRows E)
    (T D : ∀ j, A → E j →L[ℂ] E j) : Prop :=
  ∀ j i p (x : E j), ‖inner ℂ (R.basis j i) (T j p x)‖ ≤
    R.weight j i * ‖inner ℂ (R.basis j i) (D j p x)‖

open Langlands.Automorphic.GroupSchemeFunctions

variable {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (labels : Set (Label F G hsmooth))
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F))
variable (B : Datum hG A)
variable {f k : AdelicGroupPoints F G → ℂ} (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G)))
  (hk : Integrable k (Measure.haar : Measure (AdelicGroupPoints F G)))
  (S : Slice B) (hsf : IsAdelicSmoothFunction F G f) (hcf : HasCompactSupport f)
  (hsk : IsAdelicSmoothFunction F G k) (hck : HasCompactSupport k)

include S hsf hcf hsk hck in
/-- Joint trace bound for the main component, given a comparison with a smooth
compactly supported auxiliary test. -/
theorem main_traceNormEstimate_of_rows
    (hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G)
    (R : SpectralRows (fun j : labels => ↥(mainSpace j.val L V B)))
    (hrow : R.Comparison (fun j => mainOp j.val L V B hf) (fun j => mainOp j.val L V B hk)) :
    TraceNormEstimate (fun j : labels => mainOp j.val L V B hf) :=
  S.traceNormEstimate_of_rows hf B.norm_action B.orbit (B.action_lift hθ)
    (fun j : labels => mainSpace j.val L V B) B.U
    (S.fourierRegular_of_adelicSmooth hsmooth hsf hcf) R hk
    (S.fourierRegular_of_adelicSmooth hsmooth hsk hck) hrow

variable {κ : Type w}
  {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G) B.θ}
  {HP : κ → Type v} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
  [∀ l, CompleteSpace (HP l)]
  {HQ : (Σ l, RegularClass (levi l)) → Type v} [∀ i, NormedAddCommGroup (HQ i)]
  [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
  (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G)) B.θ B.ω B.a
    (AdelicGroupPoints.rationalSubgroup F G) levi HP HQ)

include S hsf hcf hsk hck in
/-- Joint trace bound for one proper regular class with the actual transfer
and intertwining operator at zero. -/
theorem proper_traceNormEstimate_of_rows (i : Σ l, RegularClass (levi l))
    (hz : ∀ x y, P.ρP i.1 (B.lift x) y = y)
    (R : SpectralRows (fun j : labels => ↥(selectedSpan ((selected j.val L V B P).selected i.1))))
    (hrow : R.Comparison (fun j p => (piDisc j.val L V B P hf p).proper i)
      (fun j p => (piDisc j.val L V B P hk p).proper i)) :
    TraceNormEstimate (fun (j : labels) p => (piDisc j.val L V B P hf p).proper i) :=
  S.traceNormEstimate_of_rows hf (P.norm_ρP i.1) (P.aestronglyMeasurable i.1) hz
    (fun j : labels => selectedSpan ((selected j.val L V B P).selected i.1)) (P.twistOp i)
    (S.fourierRegular_of_adelicSmooth hsmooth hsf hcf) R hk
    (S.fourierRegular_of_adelicSmooth hsmooth hsk hck) hrow

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
