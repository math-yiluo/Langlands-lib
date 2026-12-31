import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSchwartzDensity
import Langlands.TraceFormula.Ordinary.Products

/-! # Central Cartan Schwartz tests on the two copies of SL₂ -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate Langlands.HarishChandraSchwartz
open scoped Pointwise

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Z" => Subgroup.center G

/-- The product of the two Cartan weights. -/
def productWeight (z : G × G) : ℝ := π.cartanWeight z.1 * π.cartanWeight z.2

/-- Sum of the two Cartan levels. -/
def productLength (z : G × G) : ℝ := π.cartanLength z.1 + π.cartanLength z.2

theorem productWeight_pos (z : G × G) : 0 < π.productWeight z :=
  mul_pos (π.cartanWeight_pos _) (π.cartanWeight_pos _)

omit [LocallyCompactSpace F] in
theorem productLength_nonneg (z : G × G) : 0 ≤ π.productLength z :=
  add_nonneg (π.cartanLength_nonneg _) (π.cartanLength_nonneg _)

/-- Central tests on two copies with the opposite character on the second factor. -/
abbrev ProductSchwartz (ζ : Z →* Circle) :=
  CentralSchwartz π.productWeight π.productLength ((Z).prod Z) (prodCharacter ζ ζ⁻¹)

/-- The elementary tensor in the two-copy space. -/
def schwartzTensor (f g : π.GroupSchwartz ζ) : π.ProductSchwartz ζ := by
  have : Nonempty (CompactOpenSubgroup G) := ⟨compactIntegral⟩
  exact (⟨_, tensorConj_mem_centralSchwartz π.cartanWeight_pos π.cartanLength_nonneg
    (CentralSchwartz.coe_mem f) (CentralSchwartz.coe_mem g)⟩ :
    CentralSchwartz.submodule π.productWeight π.productLength ((Z).prod Z) (prodCharacter ζ ζ⁻¹))

@[simp] theorem schwartzTensor_apply (f g : π.GroupSchwartz ζ) (z : G × G) :
    π.schwartzTensor f g z = f z.1 * conj (g z.2) := rfl

theorem continuous_productSchwartz (f : π.ProductSchwartz ζ) : Continuous (f : G × G → ℂ) := by
  have : Nonempty (CompactOpenSubgroup (G × G)) := ⟨compactOpenProd compactIntegral compactIntegral⟩
  exact Space.continuous (CentralSchwartz.toSpace f)

/-- The seminorm of order `2r` controls a radial factor of order `r` in each coordinate. -/
def productSeminorm (r : ℕ) : Seminorm ℂ (π.ProductSchwartz ζ) :=
  (Space.seminorm π.productWeight π.productLength ((r*2 : ℕ) : ℝ)).comp CentralSchwartz.toSpace

theorem continuous_productSeminorm (r : ℕ) : Continuous (π.productSeminorm (ζ := ζ) r) :=
  (Space.continuous_seminorm (Ξ := π.productWeight) (σ := π.productLength) ((r*2 : ℕ) : ℝ)).comp
    CentralSchwartz.continuous_toSpace

theorem norm_productSchwartz_le (f : π.ProductSchwartz ζ) (r : ℕ) (x y : G) :
    ‖f (x,y)‖ ≤ π.productSeminorm r f * (π.radialDecay r x * π.radialDecay r y) := by
  have h := norm_le_of_nu π.productWeight_pos π.productLength_nonneg
    (Space.nu_ne_top (CentralSchwartz.toSpace f) ((r*2 : ℕ) : ℝ)) (x,y)
  have hn := π.cartanLength_nonneg x
  have hm := π.cartanLength_nonneg y
  have hxy : (π.cartanLength x + 1)^r * (π.cartanLength y + 1)^r ≤
      (1 + π.productLength (x,y))^(r*2) := by
    rw [pow_mul, sq]
    simp only [productLength]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity)
      (pow_nonneg (by linarith) _)
  rw [Real.rpow_neg (by have := π.productLength_nonneg (x,y); positivity), Real.rpow_natCast] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have hdiv := one_div_le_one_div_of_le (by positivity) hxy
  simp only [one_div] at hdiv
  refine (mul_le_mul_of_nonneg_left hdiv (π.productWeight_pos (x,y)).le).trans ?_
  apply le_of_eq
  simp only [radialDecay, radialCoeff, productWeight, cartanWeight, cartanLength, one_div,
    _root_.mul_inv_rev]
  ac_rfl

section Integral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {x y : X → SpecialLinearGroup (Fin 2) F}
  {a : X → ℂ} {r : ℕ}

theorem continuousDensity_product
    (hm : ∀ f : π.ProductSchwartz ζ, Measurable (fun z => f (x z, y z) * a z))
    (hi : Integrable (fun z => (π.radialDecay r (x z) * π.radialDecay r (y z)) * ‖a z‖) μ) :
    ContinuousDensity μ (fun (f : π.ProductSchwartz ζ) z => f (x z, y z) * a z) := by
  refine ContinuousDensity.of_majorant hi (fun f => (hm f).aestronglyMeasurable) ?_
    (fun f g => π.productSeminorm r (f - g)) ?_ ?_ ?_
  · funext z
    exact zero_mul _
  · intro f
    exact ((π.continuous_productSeminorm r).comp (continuous_id.sub continuous_const)).continuousAt
  · intro f
    simp
  · intro f g
    refine ae_of_all _ fun z => ?_
    rw [← sub_mul, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (π.norm_productSchwartz_le (f - g) r (x z) (y z)) (norm_nonneg _)

/-- Integrate a weighted evaluation of the two-copy test against a measure. -/
def productIntegral
    (h : ContinuousDensity μ (fun (f : π.ProductSchwartz ζ) z => f (x z, y z) * a z)) :
    π.ProductSchwartz ζ →L[ℂ] ℂ where
  toFun f := ∫ z, f (x z, y z) * a z ∂μ
  map_add' f g := by
    simp only [CentralSchwartz.coe_add, Pi.add_apply, add_mul]
    exact integral_add (h.integrable f) (h.integrable g)
  map_smul' c f := by
    simp only [CentralSchwartz.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul,
      RingHom.id_apply]
  cont := h.continuous_integral

end Integral

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
