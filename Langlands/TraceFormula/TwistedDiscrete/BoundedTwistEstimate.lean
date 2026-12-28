import Langlands.TraceFormula.TwistedDiscrete.SpectralRowIntegral
import Langlands.TraceFormula.TwistedDiscrete.EllipticRows

/-! # Uniform trace estimates with bounded right factors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula.L2Factorization

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open ProperLevi InfiniteAdelicGroupPoints

universe u v w r

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {J : Type w} {hs : SmoothOfRelativeDimension d G.X.hom} {B : Datum hG A}
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
  (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
  {W : J → Submodule ℂ E} [∀ j, CompleteSpace (W j)] (U : E →L[ℂ] E)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsCompact (K : Set (AdelicGroupPoints F G)))
  (f : CompactTest F G) (hf : ∀ k ∈ K, ∀ g, f.val (k * g) = f.val g)

local notation "μ" => (Measure.haar : Measure (AdelicGroupPoints F G))

/-- Compression of the normalized frequency operator after an arbitrary bounded
factor. The factor acts on the ambient space before projection onto the label. -/
def boundedTest (B : Datum hG A) (W : J → Submodule ℂ E) [∀ j, CompleteSpace (W j)]
    (j : J) (p : A) : W j →L[ℂ] W j :=
  summandCompression (W j)
    (integratedOperator μ hρ hm (B.test f.val p) (B.integrable_test f.integrable p) ∘L U)

theorem inner_boundedTest (j : J) (p : A) (y x : W j) :
    inner ℂ y (boundedTest hρ hm U f B W j p x) = inner ℂ (y : E)
      (integratedOperator μ hρ hm (B.test f.val p) (B.integrable_test f.integrable p) (U x)) := by
  simp [boundedTest, summandCompression]

variable (R : EllipticRows.{u,v,w,r} hs B ρ W K)

include hK hf in
/-- Only the output rows are differentiated, so the iteration order and weights
are independent of the right factor. -/
theorem EllipticRows.boundedComparison :
    (R.counting.rows (Nat.lt_succ_self R.exponent) R.basis).Comparison
      (boundedTest hρ hm U f B W)
      (boundedTest hρ hm U ((ellipticTest hs R.X)^[2 * (R.exponent + 1)] f) B W) := by
  apply R.counting.rows_comparison_iterate (Nat.lt_succ_self R.exponent) R.basis
    (ellipticTest hs R.X) (fun g => boundedTest hρ hm U g B W) f
  intro j i p
  rcases R.spectral j i with ho | ⟨hmass, he⟩
  · left
    intro x
    rw [inner_boundedTest]
    exact ho _ (normalized_integral_fixed hρ hm hK f hf p (U x))
  obtain ⟨s, hge, hspectral⟩ := he p
  refine Or.inr ⟨hmass, s, hge, fun g x => ?_⟩
  rw [inner_boundedTest, inner_boundedTest]
  exact Eigenrow.inner_ellipticTest hs R.X hρ hm
    (CanonicalSelectedFourier.measurable_height B.frequency p)
    ((centralDeterminant B.θa : ℂ)⁻¹ * (Circle.exp (B.frequency p (characterLog F G B.a)) : ℂ))
    hspectral g (U x)

variable [MeasurableSpace A] [BorelSpace A] (S : Slice B) (hz : ∀ x y, ρ (B.lift x) y = y)

include hz in
theorem Slice.integrable_boundedTest (hr : S.FourierRegular f.val) (j : J) (y x : W j) :
    Integrable (fun p => inner ℂ y (boundedTest hρ hm U f B W j p x)) := by
  have hw := integrable_weight_smul_heightTwistedOperator S.measure hρ (S.orbit hm hz)
    (S.integrable_splitTest f.integrable) hr.1 (fun _ => (1 : ℂ)) continuous_const
    (fun _ => norm_one) (U x)
  simp only [one_smul] at hw
  simp only [inner_boundedTest, S.integrated_eq hm hz hρ f.integrable]
  exact hw.const_inner (y : E)

include hK hf hz in
/-- One frequency majorant and one spectral basis work for all bounded factors.
The dependence on the factor is linear in its operator norm. -/
theorem EllipticRows.boundedTest_bound :
    (R.counting.rows (Nat.lt_succ_self R.exponent) R.basis).Bound
      (boundedTest hρ hm U f B W) (fun p =>
        S.frequencyMass ((ellipticTest hs R.X)^[2 * (R.exponent + 1)] f).val p * ‖U‖) := by
  let g := (ellipticTest hs R.X)^[2 * (R.exponent + 1)] f
  let Q := R.counting.rows (Nat.lt_succ_self R.exponent) R.basis
  have hr := S.fourierRegular_of_adelicSmooth hs f.property.1 f.property.2.1
  have hg := S.fourierRegular_of_adelicSmooth hs g.property.1 g.property.2.1
  refine ⟨fun p => mul_nonneg (S.frequencyMass_nonneg g.val p) (norm_nonneg U),
    (S.integrable_frequencyMass hg).mul_const _, fun j i => ?_, fun j i p x => ?_⟩
  · exact (S.integrable_boundedTest hρ hm U f hz hr j (Q.basis j i) (Q.basis j i)).aestronglyMeasurable
  rw [mul_assoc, mul_assoc]
  refine (R.boundedComparison hρ hm U hK f hf j i p x).trans
    (mul_le_mul_of_nonneg_left ?_ (Q.nonneg j i))
  rw [inner_boundedTest]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [Submodule.norm_coe, (Q.basis j).orthonormal.norm_eq_one, one_mul]
  exact (S.integrated_le_frequencyMass g.integrable hρ hm hz p (U x)).trans
    (mul_le_mul_of_nonneg_left (U.le_opNorm x) (S.frequencyMass_nonneg g.val p))

include hK hf hz R S in
/-- A uniform family of spectral row bounds at the given test level. -/
theorem EllipticRows.exists_boundedTest_bound :
    ∃ (Q : SpectralRows.{w,v,r} (fun j => ↥(W j))) (g : A → ℝ),
      Integrable g ∧ (∀ p, 0 ≤ g p) ∧
      ∀ U : E →L[ℂ] E, Q.Bound (boundedTest hρ hm U f B W) (fun p => g p * ‖U‖) := by
  let g := (ellipticTest hs R.X)^[2 * (R.exponent + 1)] f
  exact ⟨_, S.frequencyMass g.val, S.integrable_frequencyMass
    (S.fourierRegular_of_adelicSmooth hs g.property.1 g.property.2.1),
    S.frequencyMass_nonneg g.val, fun U => R.boundedTest_bound hρ hm U hK f hf S hz⟩

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
