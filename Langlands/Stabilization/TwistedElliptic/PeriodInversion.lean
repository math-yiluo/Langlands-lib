import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Fourier inversion at one for densities with open periods -/

noncomputable section

open MeasureTheory

namespace Langlands.Stabilization.TwistedElliptic.Kappa.Poisson

variable {X : Type*} [CommGroup X] [TopologicalSpace X] [IsTopologicalGroup X]
  [CompactSpace X] (U : OpenSubgroup X)

abbrev Level := Additive (X ⧸ U.toSubgroup)

/-- Inflate a complex character of the finite quotient to a continuous circle character. -/
def inflate (ψ : AddChar (Level U) ℂ) : PontryaginDual X where
  toFun x := AddChar.circleEquivComplex.symm ψ (Additive.ofMul (QuotientGroup.mk' U.toSubgroup x))
  map_one' := by rw [map_one]; exact AddChar.map_zero_eq_one _
  map_mul' x y := by rw [map_mul]; exact AddChar.map_add_eq_mul _ _ _
  continuous_toFun := by
    refine Continuous.comp (g := fun q : X ⧸ U.toSubgroup =>
      AddChar.circleEquivComplex.symm ψ (Additive.ofMul q)) continuous_of_discreteTopology ?_
    exact continuous_quotient_mk'

theorem inflate_apply (ψ : AddChar (Level U) ℂ) (x : X) :
    (inflate U ψ x : ℂ) = ψ (Additive.ofMul (QuotientGroup.mk' U.toSubgroup x)) := rfl

theorem inflate_injective : Function.Injective (inflate U) := by
  intro ψ ξ h
  ext a
  obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective U.toSubgroup a.toMul
  have eq : Additive.ofMul (QuotientGroup.mk' U.toSubgroup x) = a := congrArg Additive.ofMul hx
  rw [← eq, ← inflate_apply, ← inflate_apply, h]

theorem in_range_inflate (χ : PontryaginDual X) (h : ∀ u ∈ U, χ u = 1) :
    χ ∈ Set.range (inflate U) := by
  let g := QuotientGroup.lift U.toSubgroup χ.toMonoidHom (fun x hx => h x hx)
  let ψ : AddChar (Level U) Circle :=
    { toFun := fun x => g x.toMul
      map_zero_eq_one' := map_one g
      map_add_eq_mul' := fun _ _ => map_mul g _ _ }
  refine ⟨AddChar.circleEquivComplex ψ, ?_⟩
  apply ContinuousMonoidHom.ext
  intro x
  change AddChar.circleEquivComplex.symm (AddChar.circleEquivComplex ψ) _ = _
  rw [AddEquiv.symm_apply_apply]
  rfl

variable [MeasurableSpace X] [BorelSpace X] (m : Measure X) [m.IsHaarMeasure]

def coeff (f : X → ℂ) (χ : PontryaginDual X) : ℂ := ∫ x, (χ x : ℂ) * f x ∂m

omit [CompactSpace X] in
theorem coeff_zero (f : X → ℂ) (χ : PontryaginDual X) (u : X)
    (hu : ∀ x, f (u * x) = f x) (hn : χ u ≠ 1) : coeff m f χ = 0 := by
  have h : coeff m f χ = (χ u : ℂ) * coeff m f χ := by
    unfold coeff
    conv_lhs => rw [← integral_mul_left_eq_self (fun x => (χ x : ℂ) * f x) u]
    rw [← integral_const_mul]
    simp only [hu, map_mul, Circle.coe_mul, mul_assoc]
  have hh : ((χ u : ℂ) - 1) * coeff m f χ = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr (fun he => hn (Subtype.ext he)))

theorem hasSum_inflate_iff (f : X → ℂ) (hp : ∀ x, ∀ u ∈ U, f (u * x) = f x) (a : ℂ) :
    HasSum (coeff m f) a ↔ (∑ ψ, coeff m f (inflate U ψ)) = a := by
  have hz : ∀ χ ∉ Set.range (inflate U), coeff m f χ = 0 := by
    intro χ hn
    by_contra h
    apply hn
    apply in_range_inflate
    intro u hu
    exact by_contra fun he => h (coeff_zero m f χ u (fun x => hp x u hu) he)
  rw [← (inflate_injective U).hasSum_iff hz]
  exact ⟨fun h => (hasSum_fintype _).unique h, fun h => h ▸ hasSum_fintype _⟩

theorem sum_inflate (f : X → ℂ) (hf : Continuous f) :
    (∑ ψ, coeff m f (inflate U ψ)) =
      ∫ x, (∑ ψ, (inflate U ψ x : ℂ)) * f x ∂m := by
  simp only [coeff, Finset.sum_mul]
  rw [integral_finsetSum]
  intro ψ _
  exact (((continuous_subtype_val.comp (inflate U ψ).continuous).mul hf)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- The coefficients with the positive character convention sum to mass times value at one. -/
theorem period_inversion (f : X → ℂ) (hf : Continuous f)
    (hp : ∀ x, ∀ u ∈ U, f (u * x) = f x) :
    HasSum (coeff m f) ((m.real Set.univ : ℂ) * f 1) := by
  classical
  have hc : HasSum (coeff m (fun _ => f 1)) ((m.real Set.univ : ℂ) * f 1) := by
    have he : coeff m (fun _ => f 1) 1 = (m.real Set.univ : ℂ) * f 1 := by
      simp [coeff, integral_const, Complex.real_smul]
    rw [← he]
    apply hasSum_single
    intro χ hn
    by_contra h
    apply hn
    apply ContinuousMonoidHom.ext
    intro u
    exact by_contra fun hu => h (coeff_zero m _ χ u (fun _ => rfl) hu)
  rw [hasSum_inflate_iff U m _ hp, sum_inflate U m f hf]
  rw [hasSum_inflate_iff U m _ (fun _ _ _ => rfl), sum_inflate U m _ continuous_const] at hc
  refine Eq.trans ?_ hc
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ U
  · have he := hp 1 x hx
    rw [mul_one] at he
    rw [he]
  · have hn : Additive.ofMul (QuotientGroup.mk' U.toSubgroup x) ≠ 0 :=
      fun he => hx ((QuotientGroup.eq_one_iff _).mp he)
    simp only [inflate_apply, AddChar.sum_apply_eq_zero_iff_ne_zero.mpr hn, zero_mul]

end Langlands.Stabilization.TwistedElliptic.Kappa.Poisson
