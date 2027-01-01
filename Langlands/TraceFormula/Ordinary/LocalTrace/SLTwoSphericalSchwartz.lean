import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSphericalBound
import Langlands.TraceFormula.Ordinary.LocalTrace.SchwartzWeight
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoProductTruncation

/-! # Geometric expansion on the spherical Schwartz space of nonarchimedean SL₂ -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate Langlands.HarishChandraSchwartz
open scoped NNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Z" => Subgroup.center G

/-- The central space with the upper Borel spherical function and Cartan length. -/
abbrev SphericalSchwartz (ζ : Z →* Circle) :=
  CentralSchwartz spherical π.cartanLength Z ζ

/-- The two-copy space with the product spherical weight and sum length. -/
abbrev SphericalProduct (ζ : Z →* Circle) :=
  CentralSchwartz (fun z : G × G => spherical z.1 * spherical z.2) π.productLength
    ((Z).prod Z) (prodCharacter ζ ζ⁻¹)

local notation "S" => π.SphericalSchwartz ζ
local notation "P" => π.SphericalProduct ζ

/-- Identity on tests, with one order of decay lost in the estimate. -/
def sphericalEquiv : S ≃L[ℂ] π.GroupSchwartz ζ := by
  have : Nonempty (CompactOpenSubgroup G) := ⟨compactIntegral⟩
  refine CentralSchwartz.changeWeightEquiv (C := 2) (d := 1) (D := 1) (e := 0)
    spherical_pos π.cartanWeight_pos π.cartanLength_nonneg ?_ ?_
  · intro x
    refine (π.spherical_le_cartanWeight x).trans (mul_le_mul_of_nonneg_right ?_ (π.cartanWeight_pos x).le)
    norm_num
    linarith
  · intro x
    simpa using π.cartanWeight_le_spherical x

@[simp] theorem sphericalEquiv_apply (f : S) (x : G) : π.sphericalEquiv f x = f x := rfl

private theorem spherical_mul_le (z : G × G) :
    spherical z.1 * spherical z.2 ≤ 4 * (1 + π.productLength z)^2 * π.productWeight z := by
  have hx := π.cartanLength_nonneg z.1
  have hy := π.cartanLength_nonneg z.2
  have h := mul_le_mul (π.spherical_le_cartanWeight z.1) (π.spherical_le_cartanWeight z.2)
    (spherical_pos z.2).le ((spherical_pos z.1).le.trans (π.spherical_le_cartanWeight z.1))
  rw [mul_mul_mul_comm] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (π.productWeight_pos z).le)
  unfold productLength
  nlinarith [sq_nonneg (π.cartanLength z.1), sq_nonneg (π.cartanLength z.2), mul_nonneg hx hy]

/-- The two-copy identity on tests uses a degree-two polynomial comparison. -/
def sphericalProductEquiv : P ≃L[ℂ] π.ProductSchwartz ζ := by
  have : Nonempty (CompactOpenSubgroup (G × G)) := ⟨compactOpenProd compactIntegral compactIntegral⟩
  refine CentralSchwartz.changeWeightEquiv (Ξ := fun z : G × G => spherical z.1 * spherical z.2)
    (C := 4) (d := 2) (D := 1) (e := 0)
    (fun z => mul_pos (spherical_pos z.1) (spherical_pos z.2)) π.productWeight_pos
    π.productLength_nonneg ?_ ?_
  · intro z
    simpa using π.spherical_mul_le z
  · intro z
    simpa [productWeight] using mul_le_mul (π.cartanWeight_le_spherical z.1)
      (π.cartanWeight_le_spherical z.2) (π.cartanWeight_pos z.2).le (spherical_pos z.1).le

@[simp] theorem sphericalProductEquiv_apply (f : P) (z : G × G) :
    π.sphericalProductEquiv f z = f z := rfl

/-- The test with conjugation on the second factor. -/
def sphericalTensor (f g : S) : P :=
  π.sphericalProductEquiv.symm (π.schwartzTensor (π.sphericalEquiv f) (π.sphericalEquiv g))

@[simp] theorem sphericalTensor_apply (f g : S) (z : G × G) :
    π.sphericalTensor f g z = f z.1 * conj (g z.2) := rfl

variable (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) (hw : IsWeilQuotient F dg dt dq)
local notation "da" => (ENNReal.ofReal (π.step)⁻¹ • (volume : Measure ℝ))
local notation "μe" => Measure.prod (dg.restrict (ellipticSet F)) dg
local notation "μs" => dt.prod (dq.prod dq)
local notation "v" => orbitalWeight (volumeWeight F da)

/-- The corrected local distribution on tests defined using the spherical weight. -/
def sphericalDistribution : P →L[ℂ] ℂ :=
  (π.productDistribution dg dt ht dq hw).comp π.sphericalProductEquiv.toContinuousLinearMap

theorem sphericalDistribution_tensor (f g : S) :
    π.sphericalDistribution dg dt ht dq hw (π.sphericalTensor f g) =
      volumeGeometricSide F da dg dt dq f g := by
  change π.productDistribution dg dt ht dq hw (π.sphericalProductEquiv (π.sphericalTensor f g)) = _
  rw [sphericalTensor, ContinuousLinearEquiv.apply_symm_apply, productDistribution_tensor,
    π.schwartzDistribution_eq_volumeGeometricSide dg dt ht dq hw]
  simp only [show (π.sphericalEquiv f : G → ℂ) = f from funext (π.sphericalEquiv_apply f),
    show (π.sphericalEquiv g : G → ℂ) = g from funext (π.sphericalEquiv_apply g)]

/-- The two geometric integrals converge absolutely and give the distribution. -/
theorem sphericalDistribution_geometric (h : P) :
    let f := π.sphericalProductEquiv h
    Integrable (π.productElliptic f) μe ∧
    Integrable (fun z => π.productSplit f z * (v z.2 : ℂ)) μs ∧
    π.sphericalDistribution dg dt ht dq hw h =
      (∫ z, π.productElliptic f z ∂μe) - (1 / 2 : ℂ) * ∫ z, π.productSplit f z * (v z.2 : ℂ) ∂μs := by
  intro f
  refine ⟨(π.continuousDensity_productElliptic dg dt ht).integrable f,
    (π.continuousDensity_productVolume dg dt ht dq hw).integrable f, ?_⟩
  change π.productDistribution dg dt ht dq hw f = _
  rw [productDistribution, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    productEllipticIntegral_apply, productVolumeIntegral_apply]

/-- Before the lattice correction the constant coefficient includes the
unweighted split product with half its mass. -/
theorem sphericalDistribution_asymptotic (h : P) {δ : ℝ} (hδ : 0 < δ) :
    let f := π.sphericalProductEquiv h
    Integrable (π.productSplit f) μs ∧
    HasConstantTerm (lattice F) (regionFilter (lattice F) root δ)
      (fun T => π.productTruncatedKernel dg f T)
      (π.sphericalDistribution dg dt ht dq hw h + (1 / 2 : ℂ) * ∫ z, π.productSplit f z ∂μs) := by
  intro f
  refine ⟨(π.continuousDensity_productSplit dg dt ht dq hw).integrable f, ?_⟩
  have he := π.productTruncatedKernel_hasConstantTerm dg dt ht dq hw f hδ
  rw [productConstant, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    productOrbitalIntegral_apply] at he
  exact he

theorem sphericalDistribution_correctedConstant
    (hU : UniqueConstantTerm (lattice F) (regionFilter (lattice F) root 1))
    (h : P) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2) :
    let f := π.sphericalProductEquiv h
    π.sphericalDistribution dg dt ht dq hw h =
      constantTerm (lattice F) (regionFilter (lattice F) root δ)
        (fun T => π.productTruncatedKernel dg f T) - (1 / 2 : ℂ) * ∫ z, π.productSplit f z ∂μs :=
  π.productDistribution_eq_correctedConstant dg dt ht dq hw hU (π.sphericalProductEquiv h) hδ hδ'

variable {ω : Hecke.SmoothUnitaryCharacter (Subgroup.center (SpecialLinearGroup (Fin 2) F))}
local notation "H" => NonarchimedeanHecke Z ω
local notation "E" => sphericalProductEquiv π (ζ := Hecke.SmoothUnitaryCharacter.toMonoidHom ω)

/-- The conjugated Hecke tensors determine the corrected distribution on the
full spherical product space. -/
theorem sphericalDistribution_of_heckePair {J : π.SphericalProduct ω.toMonoidHom →L[ℂ] ℂ}
    (he : ∀ a b : H, J ((E).symm (π.heckePair a b)) =
      volumeGeometricSide F da dg dt dq a b) :
    J = π.sphericalDistribution dg dt ht dq hw := by
  have heq : J.comp (E).symm.toContinuousLinearMap =
      π.productDistribution dg dt ht dq hw :=
    π.productDistribution_of_heckePair (ω := ω) dg dt ht dq hw he
  apply ContinuousLinearMap.ext
  intro h
  have hh := DFunLike.congr_fun heq ((E) h)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply] at hh
  exact hh

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
