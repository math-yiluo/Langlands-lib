import Langlands.TraceFormula.Ordinary.Extension
import Mathlib.Topology.Algebra.PontryaginDual

/-! # Height Fourier coefficients and the chamber prescription for weighted characters -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped ENNReal
open Langlands.Global Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary.WeightedFourier

variable {M : Type*} [Group M] {E : Type*} [AddCommGroup E]
  [TopologicalSpace E] (H : M →* Multiplicative E) (Z : Subgroup M)

/-- The actual height image, written multiplicatively. -/
abbrev Heights := H.range

/-- Heights modulo those of the prescribed central subgroup. -/
abbrev ModCentre := H.range ⧸ (Z.map H).subgroupOf H.range

/-- Imaginary twists preserving the central character. -/
abbrev Axis := PontryaginDual (ModCentre H Z)

def phase (X : Heights H) (ξ : Axis H Z) : ℂ :=
  (ξ (QuotientGroup.mk X) : ℂ)⁻¹

@[simp] theorem phase_one (ξ : Axis H Z) : phase H Z 1 ξ = 1 := by simp [phase]

theorem phase_central (z : Z) (X : Heights H) (ξ : Axis H Z) :
    phase H Z (H.rangeRestrict z.val * X) ξ = phase H Z X ξ := by
  have hz : (QuotientGroup.mk (H.rangeRestrict z.val) : ModCentre H Z) = 1 :=
    QuotientGroup.eq_one_iff _ |>.mpr ⟨z.val, z.property, rfl⟩
  rw [phase, QuotientGroup.mk_mul, hz, one_mul, phase]

@[simp] theorem norm_phase (X : Heights H) (ξ : Axis H Z) : ‖phase H Z X ξ‖ = 1 := by
  simp [phase]

variable [MeasurableSpace (Axis H Z)] (dξ : Measure (Axis H Z))

/-- Fourier coefficient on a regular imaginary axis, with inverse phase. -/
def coefficient (X : Heights H) (j : Axis H Z → ℂ) : ℂ :=
  ∫ ξ, j ξ * phase H Z X ξ ∂dξ

@[simp] theorem coefficient_one (j : Axis H Z → ℂ) :
    coefficient H Z dξ 1 j = ∫ ξ, j ξ ∂dξ := by simp [coefficient]

theorem coefficient_central (z : Z) (X : Heights H) (j : Axis H Z → ℂ) :
    coefficient H Z dξ (H.rangeRestrict z.val * X) j = coefficient H Z dξ X j := by
  simp only [coefficient, phase_central]

theorem coefficient_twist [MeasurableMul (Axis H Z)] [Measure.IsMulLeftInvariant dξ]
    (X : Heights H) (j : Axis H Z → ℂ)
    (η : Axis H Z) :
    coefficient H Z dξ X (fun ξ => j (η * ξ)) =
      (η (QuotientGroup.mk X) : ℂ) * coefficient H Z dξ X j := by
  unfold coefficient phase
  rw [← integral_mul_left_eq_self (μ := dξ)
    (fun ξ => j ξ * (ξ (QuotientGroup.mk X) : ℂ)⁻¹) η, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  let x : ModCentre H Z := QuotientGroup.mk X
  change j _ * (ξ x : ℂ)⁻¹ = (η x : ℂ) * (j _ * ((η x * ξ x : Circle) : ℂ)⁻¹)
  rw [Circle.coe_mul]
  field_simp

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A linear family of weighted traces on a regular contour. -/
def linearCoefficient (X : Heights H) (j : Axis H Z → V →ₗ[ℂ] ℂ)
    (hi : ∀ f, Integrable (fun ξ => j ξ f * phase H Z X ξ) dξ) : V →ₗ[ℂ] ℂ where
  toFun f := coefficient H Z dξ X (fun ξ => j ξ f)
  map_add' f g := by
    simp only [coefficient, map_add, add_mul]
    exact integral_add (hi f) (hi g)
  map_smul' c f := by
    simp only [coefficient, map_smul, RingHom.id_apply, smul_eq_mul, mul_assoc, integral_const_mul]

section Chambers

variable [MeasurableSpace E] {I : Type*} [Fintype I]

/-- Relative chamber volume inside the chosen ball. -/
def weight (μ : Measure E) (ball : Set E) (chamber : I → Set E) (i : I) : ℝ :=
  μ.real (chamber i ∩ ball) / μ.real ball

omit [AddCommGroup E] [TopologicalSpace E] in
theorem sum_weight (μ : Measure E) (ball : Set E) (chamber : I → Set E)
    (hpos : 0 < μ.real ball) (hf : μ ball ≠ ∞)
    (hm : ∀ i, MeasurableSet (chamber i ∩ ball))
    (hd : Pairwise fun i j => Disjoint (chamber i ∩ ball) (chamber j ∩ ball))
    (hc : (⋃ i, chamber i ∩ ball) =ᵐ[μ] ball) : ∑ i, weight μ ball chamber i = 1 := by
  unfold weight
  rw [← Finset.sum_div, ← measureReal_iUnion_fintype hd hm
    (fun _ => ne_top_of_le_ne_top hf (measure_mono Set.inter_subset_right)),
    measureReal_congr hc, div_self hpos.ne']

variable [Module ℝ E] (μ : Measure E) (ball : Set E) (chamber : I → Set E)
  (ε : I → E →ₗ[ℝ] ℝ)

/-- The chamber mean of the Fourier coefficients at small real shifts.
`j i` is evaluated on the regular axis through the shift `ε i`. -/
def shifted (X : Heights H) (j : I → Axis H Z → ℂ) : ℂ :=
  ∑ i, (weight μ ball chamber i : ℂ) *
    (coefficient H Z dξ X (j i) * Real.exp (-ε i (Multiplicative.toAdd X.val)))

theorem shifted_one (j : I → Axis H Z → ℂ) :
    shifted H Z dξ μ ball chamber ε 1 j =
      ∑ i, (weight μ ball chamber i : ℂ) * ∫ ξ, j i ξ ∂dξ := by
  simp [shifted]

/-- If every corrected contour gives the regular value, their chamber
mean is that value. -/
theorem shifted_eq (hw : ∑ i, weight μ ball chamber i = 1) (X : Heights H)
    (j : I → Axis H Z → ℂ) (a : ℂ)
    (he : ∀ i, coefficient H Z dξ X (j i) * Real.exp (-ε i (Multiplicative.toAdd X.val)) = a) :
    shifted H Z dξ μ ball chamber ε X j = a := by
  simp only [shifted, he, ← Finset.sum_mul, ← Complex.ofReal_sum, hw, Complex.ofReal_one,
    one_mul]

theorem shifted_twist [MeasurableMul (Axis H Z)] [Measure.IsMulLeftInvariant dξ] (X : Heights H)
    (j : I → Axis H Z → ℂ) (η : Axis H Z) :
    shifted H Z dξ μ ball chamber ε X (fun i ξ => j i (η * ξ)) =
      (η (QuotientGroup.mk X) : ℂ) * shifted H Z dξ μ ball chamber ε X j := by
  unfold shifted
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coefficient_twist]
  ring

/-- Linear chamber prescription on the test space. -/
def linearShifted (X : Heights H) (j : I → Axis H Z → V →ₗ[ℂ] ℂ)
    (hi : ∀ i f, Integrable (fun ξ => j i ξ f * phase H Z X ξ) dξ) : V →ₗ[ℂ] ℂ :=
  ∑ i, ((weight μ ball chamber i : ℂ) * Real.exp (-ε i (Multiplicative.toAdd X.val))) •
    linearCoefficient H Z dξ X (j i) (hi i)

theorem linearShifted_apply (X : Heights H) (j : I → Axis H Z → V →ₗ[ℂ] ℂ)
    (hi : ∀ i f, Integrable (fun ξ => j i ξ f * phase H Z X ξ) dξ) (f : V) :
    linearShifted H Z dξ μ ball chamber ε X j hi f =
      shifted H Z dξ μ ball chamber ε X (fun i ξ => j i ξ f) := by
  simp only [shifted, linearShifted, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, mul_comm (↑(Real.exp _ ) : ℂ)]
  rfl

end Chambers

section Places

open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] (S : Finset (Place F)) (Z₀ : Subgroup (AdelicGroupPoints F G))

/-- The Fourier axis on the finite product with the central character fixed. -/
abbrev placesAxis := Axis (placesHeight F G S) (CentralFibre.localCenter S Z₀)

end Places
end Langlands.TraceFormula.Ordinary.WeightedFourier
