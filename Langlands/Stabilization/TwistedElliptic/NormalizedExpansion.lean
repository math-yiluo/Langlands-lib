import Langlands.Stabilization.TwistedElliptic.RationalPairing
import Langlands.Stabilization.TwistedElliptic.EndoscopicExpansion
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The moving Haar measure and the normalized elliptic expansion -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints Centralizer Endoscopy Endoscopy.Data
  Endoscopy.Parameter Endoscopy.Generic Coefficient CoefficientConversion

universe u v

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {hG : IsConnectedReductive G} {Γ : Set (EllipticPoint hG θ)}
  {ω : Character G} {f : Test G}

namespace MovingHaar

abbrev Space (θ : G ≅ G) := RealCharacterDual F G ⧸ fixedSpace θ

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (e : Space θ ≃ₗ[ℝ] E) (ν : Measure E) [ν.IsAddHaarMeasure]

/-- The moving difference in linear coordinates on the quotient. -/
def difference : Module.End ℝ E := e.toLinearMap ∘ₗ quotientDifference θ ∘ₗ e.symm.toLinearMap

omit [NumberField F] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem determinant : LinearMap.det (difference e) = LinearMap.det (quotientDifference θ) :=
  LinearMap.det_conj (quotientDifference θ) e

omit [NumberField F] in
theorem pushforward (hr : SplitRegular θ) :
    Measure.map (difference e) ν = Real.toNNReal (jacobian θ)⁻¹ • ν := by
  have hn : LinearMap.det (difference e) ≠ 0 := by
    rw [determinant]
    exact abs_pos.mp (jacobian_pos θ hr)
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar ν hn, determinant, abs_inv]
  rfl

/-- Ratio of the pushed-forward measure to the original measure. -/
def ratio (hr : SplitRegular θ) : ℝ := by
  let : IsFiniteMeasureOnCompacts (Measure.map (difference e) ν) := by
    rw [pushforward e ν hr]
    infer_instance
  let : (Measure.map (difference e) ν).IsAddLeftInvariant := by
    rw [pushforward e ν hr]
    infer_instance
  exact (Measure.addHaarScalarFactor (Measure.map (difference e) ν) ν : ℝ)

omit [NumberField F] in
theorem ratio_eq (hr : SplitRegular θ) : ratio e ν hr = (jacobian θ)⁻¹ := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  unfold ratio
  simp only [pushforward e ν hr, Measure.addHaarScalarFactor_smul,
    Measure.addHaarScalarFactor_self, smul_eq_mul, mul_one,
    Real.coe_toNNReal _ (inv_nonneg.mpr (jacobian_pos θ hr).le)]

omit [NumberField F] in
theorem change_integral (hr : SplitRegular θ) (φ : E → ℂ) :
    (∫ x, φ x ∂Measure.map (difference e) ν) = (ratio e ν hr : ℂ) * ∫ x, φ x ∂ν := by
  rw [pushforward e ν hr, integral_smul_nnreal_measure, ratio_eq e ν hr]
  change ((Real.toNNReal (jacobian θ)⁻¹ : ℝ) • (∫ x, φ x ∂ν)) = _
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr (jacobian_pos θ hr).le), Complex.real_smul]

/-- The change of measure removes the Jacobian in the rational expansion. -/
theorem trace (hr : SplitRegular θ) (M : EllipticMeasures hG θ) :
    (ratio e ν hr : ℂ) * M.ellipticTrace Γ ω f = ∑' p : Γ, M.term ω f p.val := by
  rw [ratio_eq e ν hr, Complex.ofReal_inv, EllipticMeasures.ellipticTrace,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (jacobian_pos θ hr).ne')]

end MovingHaar

namespace NormalizedExpansion

variable {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {L : QuasiSplitChart F} {D : TwistedInnerForm θ L} {Q : Set (EllipticEndoscopy L)}
  {ha : EndoscopicAutomorphismStatement.{0}}
  {M : EllipticMeasures hG θ} {N : StableMeasures hG θ}
  {m : (A : Q) → A.val.Measures D ha} {g : (A : Q) → A.val.FunctionSpace D}

/-- Matrix data over one ambient twisted group, allowing different cocycle representatives. -/
structure Family (B : TwistedMatrixLGroup W) (Q : Set (EllipticEndoscopy L)) where
  cocycle : Q → W → ComplexGL B.n
  datum : ∀ A, EndoscopicDatum B (cocycle A)
  model : ∀ A, GlobalData F (datum A)

variable (Y : Family B Q)

/-- The comparisons required for each representative in the system. -/
structure Compatible (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)
    (m : (A : Q) → A.val.Measures D ha) : Prop where
  reductive : B.toMatrixLGroup.IsReductiveModel
  diagonal : ∀ A, HasDiagonalCartan (Y.datum A).dual
  pairing : ∀ A, Nonempty (RationalPairing θ (Y.model A))
  invariants : ∀ A, Invariants (m A) M (Y.model A)
  indices : ∀ A, IndexEquality (U := Y.datum A) (m A) M N

/-- The two expansions, on the same transferred functions and stable measures. -/
def Identity (M : EllipticMeasures hG θ) (m : (A : Q) → A.val.Measures D ha)
    (f : Test G) (g : (A : Q) → A.val.FunctionSpace D)
    (Γ : Set (EllipticPoint hG θ)) (ω : Character G) : Prop :=
  (∀ A : Q, Summable ((m A).term (g A))) ∧
  (Summable fun p : Γ => M.term ω f p.val) ∧
  (Summable fun A : Q => (ksCoefficient (Y.model A) : ℂ) * (m A).ST (g A)) ∧
  (Summable fun A : Q => (mwCoefficient (Y.model A) : ℂ) * (m A).ST (g A)) ∧
  M.ellipticTrace Γ ω f = ∑' A : Q, (ksCoefficient (Y.model A) : ℂ) * (m A).ST (g A) ∧
  (∑' p : Γ, M.term ω f p.val) = ∑' A : Q, (mwCoefficient (Y.model A) : ℂ) * (m A).ST (g A)

theorem convert (h : Compatible Y M N m) (hs : SplitCentreStatement.{0})
    (hi : EllipticIndexStatement.{0}) (hr : SplitRegular θ)
    (hp : Summable fun p : Γ => M.term ω f p.val)
    (ht : EndoscopicExpansion.Identity M N m f g Γ ω) : Identity Y M m f g Γ ω := by
  have hk (A : Q) : (ksCoefficient (Y.model A) : ℂ) = ((m A).coefficient M N : ℂ) := by
    have a := (ks_iff (h.invariants A) h.reductive (h.diagonal A) (N.index_pos hi)
      ((m A).ratio_spec M hs).1).mpr (h.indices A)
    rw [a, Complex.ofReal_ratCast]
  have hw (A : Q) : (mwCoefficient (Y.model A) : ℂ) * (m A).ST (g A) =
      (jacobian θ : ℂ)⁻¹ * (((m A).coefficient M N : ℂ) * (m A).ST (g A)) := by
    obtain ⟨P⟩ := h.pairing A
    have a := (mw_iff P.coordinates (h.invariants A) h.reductive (h.diagonal A) (N.index_pos hi)
      ((m A).ratio_spec M hs).1).mpr (h.indices A)
    rw [← Complex.ofReal_ratCast, ← a, Complex.ofReal_div, div_eq_mul_inv]
    ring
  refine ⟨ht.1, hp, ?_, ?_, ?_, ?_⟩
  · simp_rw [hk]
    exact ht.2.1
  · simp_rw [hw]
    exact ht.2.1.mul_left _
  · simp_rw [hk]
    exact ht.2.2
  · simp_rw [hw]
    rw [tsum_mul_left, ← ht.2.2, EllipticMeasures.ellipticTrace,
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (jacobian_pos θ hr).ne')]

theorem Identity.with_moving_haar (h : Identity Y M m f g Γ ω) (hr : SplitRegular θ)
    {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (e : MovingHaar.Space θ ≃ₗ[ℝ] E)
    (ν : Measure E) [ν.IsAddHaarMeasure] :
    (MovingHaar.ratio e ν hr : ℂ) * M.ellipticTrace Γ ω f =
      ∑' A : Q, (mwCoefficient (Y.model A) : ℂ) * (m A).ST (g A) := by
  rw [MovingHaar.trace e ν hr]
  exact h.2.2.2.2.2

end NormalizedExpansion

end Langlands.Stabilization.TwistedElliptic
