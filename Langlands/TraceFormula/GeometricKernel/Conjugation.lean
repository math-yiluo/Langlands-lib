import Langlands.TraceFormula.GeometricKernel.Evaluation

/-! # Conjugation of a geometric test and right translation of the cutoffs -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints
  ArthurParabolicSpaces ArthurTruncation TwistedParabolic RestrictionSplitCentre

section Group

variable {A : Type*} [Group A]

/-- Pull back a test along `g δ₀ ↦ z (g δ₀) z⁻¹` using the left chart. -/
def conjugateTest (θ : A ≃* A) (z : A) : (A → ℂ) →ₗ[ℂ] (A → ℂ) where
  toFun f g := f (z * g * (θ z)⁻¹)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem conjugateTest_mul (θ : A ≃* A) (z w : A) (f : A → ℂ) :
    conjugateTest θ (z * w) f = conjugateTest θ w (conjugateTest θ z f) := by
  funext x
  change f (z * w * x * (θ (z * w))⁻¹) = f (z * (w * x * (θ w)⁻¹) * (θ z)⁻¹)
  simp only [map_mul, mul_inv_rev, mul_assoc]

theorem rationalSum_conjugate (P : Subgroup A) (θ : A ≃* A) (ω : A →* Circle)
    (f : A → ℂ) (s : Set A) (x y n z : A) :
    rationalSum P θ ω (conjugateTest θ z f) s (x * z) (y * z) n =
      (ω z : ℂ) * rationalSum P θ ω f s x y n := by
  rw [rationalSum, rationalSum, ← tsum_mul_left]
  apply tsum_congr
  intro p
  by_cases hp : p.val ∈ s
  · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
    change (ω (y * z) : ℂ) * f (z * ((x * z)⁻¹ * p.val * θ (n * (y * z))) * (θ z)⁻¹) = _
    have h : z * ((x * z)⁻¹ * p.val * θ (n * (y * z))) * (θ z)⁻¹ = x⁻¹ * p.val * θ (n * y) := by
      rw [← mul_assoc n, map_mul]
      group
    rw [h, map_mul, Circle.coe_mul, mul_comm (ω y : ℂ), mul_assoc]
  · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero]

variable [MeasurableSpace A]

theorem centralAverage_conjugate {Z : Subgroup A} (hZ : Z ≤ Subgroup.center A)
    (dz : Measure Z) (θ : A ≃* A) (z : A) (f : A → ℂ) :
    centralAverage Z dz (conjugateTest θ z f) = conjugateTest θ z (centralAverage Z dz f) := by
  funext x
  change (∫ a : Z, f (z * (a.val * x) * (θ z)⁻¹) ∂dz) =
    ∫ a : Z, f (a.val * (z * x * (θ z)⁻¹)) ∂dz
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  rw [← mul_assoc, Subgroup.mem_center_iff.mp (hZ a.property) z]
  simp only [mul_assoc]

theorem parabolicKernel_conjugate (P N : Subgroup A) (Λ : Subgroup N)
    (dq : Measure (LeftCosetSpace Λ)) (θ : A ≃* A) (ω : A →* Circle)
    (f : A → ℂ) (s : Set A) (x y z : A) :
    parabolicKernel P N Λ dq θ ω (conjugateTest θ z f) s (x * z) (y * z) =
      (ω z : ℂ) * parabolicKernel P N Λ dq θ ω f s x y := by
  simp only [parabolicKernel, quotientSum, rationalSum_conjugate, integral_const_mul]

omit [MeasurableSpace A] in
theorem parabolicDiagonal_shift (Γ P : Subgroup A) (cut : A → ℂ) (K L : A → A → ℂ)
    (x z : A) (a : ℂ) (h : ∀ y, K (y * z) (y * z) = a * L y y) :
    parabolicDiagonal Γ P cut K (x * z) =
      a * parabolicDiagonal Γ P (fun y => cut (y * z)) L x := by
  rw [parabolicDiagonal, parabolicDiagonal, ← tsum_mul_left]
  refine tsum_congr fun c => ?_
  dsimp only
  rw [← mul_assoc _ x z, h, mul_left_comm]

end Group

namespace Adelic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)

local notation "A" => AdelicGroupPoints F G

/-- Pullback on two-sided adelic tests. -/
def conjugation (θ : G ≅ G) (z : A) : tests F G →ₗ[ℂ] tests F G :=
  (conjugateTest (adelicPointsIso F θ).toMulEquiv z).restrict (by
    intro f hf
    obtain ⟨d, hd⟩ := hG.exists_smoothOfRelativeDimension
    exact isAdelicTestFunction_comp_mul_mul hd (show IsAdelicTestFunction F G f from hf)
      z (adelicPointsIso F θ z)⁻¹)

theorem kernel_conjugate (J : Set (characterLattice T)) (θ : G ≅ G) (ω : A →* Circle)
    (f : A → ℂ) (s : Set A) (x y z : A) :
    kernel i ν hG J θ ω (conjugateTest (adelicPointsIso F θ).toMulEquiv z f) s (x * z) (y * z) =
      (ω z : ℂ) * kernel i ν hG J θ ω f s x y := by
  unfold kernel average
  rw [centralAverage_conjugate (canonicalSubgroup_le_center F G)]
  exact parabolicKernel_conjugate _ _ _ _ _ _ _ _ _ _ _

variable {i ν} [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
  (D : RelativeRootReflectionData i) {θ : G ≅ G} (b : BasedAction i ν θ)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

/-- Move only the truncation factors by right translation. -/
def shiftedDiagonal (p : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A) (z : A) : A → ℂ :=
  letI := indices hG hi b.perm
  modifiedDiagonal (rationalSubgroup F G) (fun I => parabolic i ν (roots b.perm I))
    (exponent b.perm)
    (fun I x => (tauHat hG hi D b.perm I (height hi hK hρ (x * z) - p) : ℂ))
    (fun I => kernel i ν hG (roots b.perm I) θ ω f s)

theorem diagonal_conjugate (p : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A) (x z : A) :
    diagonal hG hi D b hK hρ p ω (conjugateTest (adelicPointsIso F θ).toMulEquiv z f) s (x * z) =
      (ω z : ℂ) * shiftedDiagonal hG hi D b hK hρ p ω f s z x := by
  unfold diagonal shiftedDiagonal modifiedDiagonal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mul_left_comm (ω z : ℂ)]
  exact congrArg (_ * ·) (parabolicDiagonal_shift _ _ _ _ _ x z _
    (fun y => kernel_conjugate hG i ν _ θ ω f s y y z))

theorem shiftedDiagonal_of_mem (p : V T) (ω : A →* Circle) (f : A → ℂ) (s : Set A)
    {z : A} (hz : z ∈ K) :
    shiftedDiagonal hG hi D b hK hρ p ω f s z = diagonal hG hi D b hK hρ p ω f s := by
  simp only [shiftedDiagonal, diagonal, height, hK.height_mul_right _ hz]

end Adelic

end Langlands.TraceFormula.GeometricKernel
