import Langlands.TraceFormula.GeometricKernel.RegularOrbitBound
import Langlands.TraceFormula.GeometricKernel.RegularCellWeight

/-! # Absolute orbital integrals for individual Levi cells -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange PositiveRealTorus
  ArthurParabolicSpaces Stabilization.TwistedElliptic AdelicSiegelFactors RepresentationGrowth

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : Data F G} {θ : G ≅ G} {b : BasedAction D.i D.ν θ}
  {hθ : FixesPair D.i D.ν θ} {hb : b.Transports} {s : Regular θ}
  {M : OrbitalMeasures θ (regularPoint s)} (L : D.FlagMeasures b hθ hb s M)
  (T : CentreMeasures D.reductive θ)

attribute [local instance] Data.mono centralizerTorusAffine componentAdelicTopology
attribute [local instance] leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace

local notation "A" => AdelicGroupPoints F G
local notation "Z" => canonicalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "Q" => LeftQuotient (fixedPositiveCentre θ)
local notation "τ" => adelicPointsIso F θ
local notation "d" => Subtype.val (regularPoint s)
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "B" => twistedCentralizer (τ) (d)
local notation "e" => fullOrbitProduct D.reductive θ (regularPoint s)
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "j" => jacobian θ

variable (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))
  [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]

local notation "W" => LeviWall D b s
local notation "𝓙" => leviPatterns D b hθ hb s
local notation "μ" => T.fullOrbitMeasure M
local notation "Ψ" => L.leviMajorant T

/-- Pull the cell volume back from the norm-one orbit. -/
def FlagMeasures.fullCellWeight (J : Set (W)) (p : V D.torus) (q : LeftQuotient (B)) : ℂ :=
  L.leviCellWeight m S J p ((e).symm q).2.out

theorem FlagMeasures.measurable_fullCellWeight (J : Set (W)) (p : V D.torus) :
    Measurable (L.fullCellWeight m S J p) := by
  let φ := fun q : LeftQuotient (C) => L.leviCellWeight m S J p q.out
  have hw : Measurable φ := by
    apply (measurable_quotient_iff (C)
      (isClosed_twistedCentralizer _ (continuous_normOneTwist θ) _) φ).2
    have he : φ ∘ leftQuotientMap (C) = L.leviCellWeight m S J p := by
      funext x
      exact LeftCosetSpace.apply_out_mk (C) (f := L.leviCellWeight m S J p)
        (fun c hc => L.leviCellWeight_mul m S J p ⟨c,hc⟩) x
    rw [he]
    exact L.measurable_leviCellWeight m S J p
  exact hw.comp (measurable_snd.comp (e).symm.continuous.measurable)

theorem FlagMeasures.fullCellWeight_product (J : Set (W)) (p : V D.torus) (q : Q) (x : H) :
    L.fullCellWeight m S J p ((e) (q,leftQuotientMap (C) x)) = L.leviCellWeight m S J p x := by
  rw [fullCellWeight,Homeomorph.symm_apply_apply]
  exact LeftCosetSpace.apply_out_mk (C) (f := L.leviCellWeight m S J p)
    (fun c hc => L.leviCellWeight_mul m S J p ⟨c,hc⟩) x

/-- The weighted orbital integrand for a single cell, with the vanishing
convention for characters nontrivial on the full centralizer. -/
def FlagMeasures.cellOrbitalFunction (J : Set (W)) (ω : A →* Circle) (f : A → ℂ)
    (p : V D.torus) (q : LeftQuotient (B)) : ℂ :=
  if ∀ a : B, ω a.val = 1 then
    L.fullCellWeight m S J p q * (ω q.out : ℂ) *
      T.fixedAverage f (q.out⁻¹ * (d) * (τ) q.out)
  else 0

local notation "Φ" => L.cellOrbitalFunction T m S

/-- A single signed term with the same normalization as the full orbit. -/
def FlagMeasures.cellOrbital (J : Set (W)) (ω : A →* Circle) (f : A → ℂ) (p : V D.torus) : ℂ :=
  (j : ℂ) * ((L.covolume : ℂ) * ∫ q, Φ J ω f p q ∂μ)

omit [BorelSpace (centralizerParameter s m)] in
theorem FlagMeasures.cellOrbital_independent (S' : TorusSection (identityComponent m.Z)) :
    L.cellOrbital T m S = L.cellOrbital T m S' := by
  funext J ω f p
  unfold cellOrbital cellOrbitalFunction fullCellWeight
  rw [L.leviCellWeight_independent m S S']

variable {ω : AdelicGroupPoints F G →* Circle}

omit [BorelSpace (centralizerParameter s m)] in
theorem FlagMeasures.cellOrbitalFunction_mk (J : Set (W)) (f : A → ℂ) (p : V D.torus) (x : A) :
    Φ J ω f p (leftQuotientMap (B) x) =
    if ∀ a : B, ω a.val = 1 then
      L.fullCellWeight m S J p (leftQuotientMap (B) x) * (ω x : ℂ) *
        T.fixedAverage f (x⁻¹ * (d) * (τ) x)
    else 0 := by
  unfold cellOrbitalFunction
  split
  · rename_i ht
    apply LeftCosetSpace.apply_out_mk (B) (f := fun y =>
      L.fullCellWeight m S J p (leftQuotientMap (B) x) * (ω y : ℂ) *
        T.fixedAverage f (y⁻¹ * (d) * (τ) y))
    intro a ha y
    rw [map_mul,show ω a = 1 from ht ⟨a,ha⟩,one_mul,twistedConj_left_mul (τ) (d) ⟨a,ha⟩ y]
  · rfl

theorem FlagMeasures.measurable_cellOrbitalFunction (hω : Continuous ω)
    (J : Set (W)) {f : A → ℂ} (hf : Continuous f) (p : V D.torus) :
    Measurable (Φ J ω f p) := by
  apply (measurable_quotient_iff (B) (isClosed_twistedCentralizer (τ) (τ).continuous _) _).2
  simp only [Function.comp_def,L.cellOrbitalFunction_mk]
  by_cases ht : ∀ a : B, ω a.val = 1
  · simp only [ite_eq_left ht]
    have hu : Continuous (fun x : A => x⁻¹ * (d) * (τ) x) :=
      (continuous_id.inv.mul_const (d)).mul (τ).continuous
    exact (((L.measurable_fullCellWeight m S J p).comp
      (leftQuotient_isOpenQuotientMap (B)).continuous.measurable).mul
      (continuous_subtype_val.comp hω).measurable).mul
        ((T.measurable_fixedAverage hf).comp hu.measurable)
  · simp only [ite_eq_right ht]
    exact measurable_const

theorem FlagMeasures.sum_cellOrbitalFunction (ω : A →* Circle) (f : A → ℂ)
    (p : V D.torus) (q : LeftQuotient (B)) :
    (∑ J ∈ 𝓙, Φ J ω f p q) = L.fullOrbitalFunction T ω f p q := by
  unfold cellOrbitalFunction fullOrbitalFunction fullHeightWeight fullCellWeight
  by_cases ht : ∀ a : B, ω a.val = 1
  · simp only [ite_eq_left ht,← Finset.sum_mul,L.sum_leviCellWeight]
  · simp only [ite_eq_right ht,Finset.sum_const_zero]

theorem FlagMeasures.sum_norm_cellOrbitalFunction (ω : A →* Circle) (f : A → ℂ)
    (p : V D.torus) (q : LeftQuotient (B)) :
    (∑ J ∈ 𝓙, ‖Φ J ω f p q‖) = if ∀ a : B, ω a.val = 1 then Ψ f p q else 0 := by
  unfold cellOrbitalFunction fullCellWeight leviMajorant fullLeviMass
  by_cases ht : ∀ a : B, ω a.val = 1
  · simp only [ite_eq_left ht,norm_mul,Circle.norm_coe,mul_one,← Finset.sum_mul,
      L.sum_norm_leviCellWeight]
  · simp only [ite_eq_right ht,norm_zero,Finset.sum_const_zero]

theorem FlagMeasures.sum_norm_cellOrbitalFunction_le (ω : A →* Circle) (f : A → ℂ)
    (p : V D.torus) (q : LeftQuotient (B)) :
    (∑ J ∈ 𝓙, ‖Φ J ω f p q‖) ≤ Ψ f p q := by
  rw [L.sum_norm_cellOrbitalFunction]
  split
  · exact le_rfl
  · exact mul_nonneg (L.leviMass_nonneg p _) (norm_nonneg _)

variable (hr : SplitRegular θ) (hω : Continuous ω)

include hr hω

theorem FlagMeasures.integrable_cellOrbitalFunction {J : Set (W)} (hJ : J ∈ 𝓙)
    {f : A → ℂ} (hf : Continuous f) (hc : HasCompactSupport f) (p : V D.torus) :
    Integrable (Φ J ω f p) (μ) := by
  refine (L.integrable_leviMajorant T hr hf hc p).mono'
    (L.measurable_cellOrbitalFunction T m S hω J hf p).aestronglyMeasurable ?_
  refine ae_of_all _ fun q => ?_
  exact (Finset.single_le_sum (f := fun I => ‖Φ I ω f p q‖)
    (fun _ _ => norm_nonneg _) hJ).trans (L.sum_norm_cellOrbitalFunction_le T m S ω f p q)

theorem FlagMeasures.sum_cellOrbital {f : A → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (p : V D.torus) : (∑ J ∈ 𝓙, L.cellOrbital T m S J ω f p) = L.fullOrbital T ω f p := by
  unfold fullOrbital cellOrbital
  have hi : ∀ J ∈ 𝓙, Integrable (Φ J ω f p) (μ) :=
    fun _ hJ => L.integrable_cellOrbitalFunction T m S hr hω hJ hf hc p
  rw [← Finset.mul_sum,← Finset.mul_sum,← integral_finsetSum _ hi]
  simp only [L.sum_cellOrbitalFunction]

set_option maxHeartbeats 1000000 in
theorem FlagMeasures.integrated_regularCells (hΓ : ∀ a ∈ Γ, ω a = 1)
    (hZ : ∀ a ∈ Z, ω a = 1) (f : tests F G) (p : V D.torus) :
    (∀ J ∈ 𝓙, Integrable (Φ J ω f.val p) (μ)) ∧
    D.integrated b ω (regularClass s).val f.val p = ∑ J ∈ 𝓙, L.cellOrbital T m S J ω f.val p := by
  refine ⟨fun _ hJ => L.integrable_cellOrbitalFunction T m S hr hω hJ f.property.1.1
    f.property.2.1 p,?_⟩
  rw [L.sum_cellOrbital T m S hr hω f.property.1.1 f.property.2.1]
  exact (L.integrated_regularFullOrbital_all T hω hΓ hZ hr f p).2

set_option maxHeartbeats 1200000 in
omit hω in
/-- An order-zero estimate uniform in the character for the total variation
of the finite expansion, including the normalization of each term. -/
theorem FlagMeasures.sum_norm_cellOrbital_bound (p : V D.torus) {Ω : Set (A)} (hΩ : IsCompact Ω) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ χ : A →* Circle, Continuous χ → ∀ f : A → ℂ,
      Continuous f → Function.support f ⊆ Ω → ∀ r : ℝ, 0 ≤ r → (∀ a ∈ Ω, ‖f a‖ ≤ r) →
      (∑ J ∈ 𝓙, ‖L.cellOrbital T m S J χ f p‖) ≤ R * r := by
  obtain ⟨P,hP,h⟩ := L.integral_leviMajorant_bound T hr p hΩ
  refine ⟨‖(j : ℂ)‖ * (‖(L.covolume : ℂ)‖ * P),
    mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) hP),fun χ hχ f hf hs r hr' hb' => ?_⟩
  obtain ⟨hi,hbnd⟩ := h f hf hs
  have hc : HasCompactSupport f := HasCompactSupport.of_support_subset_isCompact hΩ hs
  have hi' : ∀ J ∈ 𝓙, Integrable (fun q => ‖Φ J χ f p q‖) (μ) :=
    fun _ hJ => (L.integrable_cellOrbitalFunction T m S hr hχ hJ hf hc p).norm
  simp only [cellOrbital,norm_mul,← Finset.mul_sum]
  rw [mul_assoc _ _ r,mul_assoc _ P r]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (LE.le.trans ?_ (hbnd r hr' hb')) (norm_nonneg _)) (norm_nonneg _)
  calc
    _ ≤ ∑ J ∈ 𝓙, ∫ q, ‖Φ J χ f p q‖ ∂μ :=
      Finset.sum_le_sum fun _ _ => norm_integral_le_integral_norm _
    _ = ∫ q, ∑ J ∈ 𝓙, ‖Φ J χ f p q‖ ∂μ := (integral_finsetSum _ hi').symm
    _ ≤ ∫ q, Ψ f p q ∂μ := integral_mono (integrable_finsetSum _ hi') hi
      (fun q => L.sum_norm_cellOrbitalFunction_le T m S χ f p q)

end Langlands.TraceFormula.Ordinary.Truncation.Data
