import Langlands.TraceFormula.Ordinary.CentralLift
import Langlands.TraceFormula.Ordinary.CentralProjection
import Mathlib.MeasureTheory.Integral.Prod

/-! # The central projection of a periodic kernel pairing -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.QuotientIntegration
open scoped CompactlySupported

namespace Langlands.TraceFormula.Ordinary.CentralProjection

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {Z : Subgroup H} (Γ : Subgroup Z) (ζ : Z →* Circle) (k : C(H, ℂ))
  (hZ : Z ≤ Subgroup.center H) (hζ : ∀ γ : Γ, ζ γ = 1)
  (hk : ∀ γ : Γ, ∀ x : H, k (γ.val.val * x) = k x)

/-- The orbit dual to translating the test, with the character weight. -/
def dualOrbit (q : LeftQuotient Γ) (x : H) : ℂ :=
  k (q.out.val⁻¹ * x) * (ζ q.out : ℂ)

include hZ hζ hk in
omit [IsTopologicalGroup H] in
theorem dualOrbit_mk (z : Z) (x : H) :
    dualOrbit Γ ζ k (leftQuotientMap Γ z) x = k (z.val⁻¹ * x) * (ζ z : ℂ) := by
  let b := descend Γ (fun a : Z => k (a.val⁻¹ * x)) (by
    intro γ a
    rw [Subgroup.coe_mul, mul_inv_rev, Subgroup.mem_center_iff.mp
      (hZ (Z.inv_mem γ.val.property)) a.val⁻¹, mul_assoc]
    exact hk γ⁻¹ _)
  rw [dualOrbit, out_mk Γ ζ hζ]
  change b (Quotient.mk _ (leftQuotientMap Γ z).out) * _ = b (leftQuotientMap Γ z) * _
  rw [Quotient.out_eq]

include hZ hζ hk in
theorem continuous_dualOrbit (cζ : Continuous ζ) :
    Continuous (Function.uncurry (dualOrbit Γ ζ k)) := by
  apply ((leftQuotient_isOpenQuotientMap Γ).prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr
  change Continuous (fun p : Z × H => dualOrbit Γ ζ k (leftQuotientMap Γ p.1) p.2)
  simp only [dualOrbit_mk Γ ζ k hZ hζ hk]
  exact (k.continuous.comp ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd)).mul
    (continuous_subtype_val.comp (cζ.comp continuous_fst))

variable [MeasurableSpace (LeftQuotient Γ)] (ν : Measure (LeftQuotient Γ))

/-- The central Fourier coefficient of the kernel, in the convention for the
pairing without complex conjugation. -/
def kernelCoeff (x : H) : ℂ := ∫ q, dualOrbit Γ ζ k q x ∂ν

variable [BorelSpace (LeftQuotient Γ)] (hν : ∀ z : Z, MeasurePreserving (rightTranslate Γ z) ν ν)

include hZ hζ hk hν in
theorem kernelCoeff_mul (z : Z) (x : H) :
    kernelCoeff Γ ζ k ν (z.val * x) = (ζ z : ℂ) * kernelCoeff Γ ζ k ν x := by
  let F := fun q => dualOrbit Γ ζ k q (z.val * x)
  have he (q) : F (rightTranslate Γ z q) = (ζ z : ℂ) * dualOrbit Γ ζ k q x := by
    induction q using Quotient.inductionOn with
    | _ a =>
      change dualOrbit Γ ζ k (leftQuotientMap Γ (a * z)) _ =
        _ * dualOrbit Γ ζ k (leftQuotientMap Γ a) _
      rw [dualOrbit_mk Γ ζ k hZ hζ hk, dualOrbit_mk Γ ζ k hZ hζ hk,
        Subgroup.coe_mul, Subgroup.mem_center_iff.mp (hZ z.property) a.val,
        mul_inv_rev, mul_assoc, inv_mul_cancel_left, map_mul ζ, Circle.coe_mul]
      ac_rfl
  have hi : (∫ q, F (rightTranslate Γ z q) ∂ν) = ∫ q, F q ∂ν :=
    (hν z).integral_comp (rightTranslate Γ z).toMeasurableEquiv.measurableEmbedding F
  simp_rw [he, integral_const_mul] at hi
  exact hi.symm

variable [CompactSpace (LeftQuotient Γ)] [IsFiniteMeasure ν] (cζ : Continuous ζ)

include hZ hζ hk cζ in
theorem continuous_kernelCoeff : Continuous (kernelCoeff Γ ζ k ν) := by
  apply continuousOn_univ.mp
  apply continuousOn_integral_of_compact_support (μ := ν)
    (f := fun x q => dualOrbit Γ ζ k q x) isCompact_univ
    ((continuous_dualOrbit Γ ζ k hZ hζ hk cζ).comp continuous_swap).continuousOn
  intro _ q _ hq
  exact (hq (Set.mem_univ q)).elim

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  (μ : Measure H) [Measure.IsMulLeftInvariant μ] [IsFiniteMeasureOnCompacts μ] [SFinite μ]

include hZ hζ hk cζ in
/-- Move translation onto the kernel before interchanging the two integrals.
The product integrand has compact support even for an unbounded kernel. -/
theorem average_pairing (f : C_c(H, ℂ)) :
    Integrable (fun q : LeftQuotient Γ =>
      (∫ x, CentralLift.translate q.out f x * k x ∂μ) * (ζ q.out : ℂ)) ν ∧
    average Γ ν ζ (fun z => ∫ x, CentralLift.translate z f x * k x ∂μ) =
      ∫ x, f x * kernelCoeff Γ ζ k ν x ∂μ := by
  let b (q : LeftQuotient Γ) (x : H) := f x * dualOrbit Γ ζ k q x
  have hb : Continuous (Function.uncurry b) :=
    (f.continuous.comp continuous_snd).mul (continuous_dualOrbit Γ ζ k hZ hζ hk cζ)
  have hs : HasCompactSupport (Function.uncurry b) := by
    apply (isCompact_univ.prod f.hasCompactSupport).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_univ.prod (isClosed_tsupport f))
    rintro ⟨q, x⟩ he
    refine ⟨Set.mem_univ _, subset_tsupport f ?_⟩
    intro hx
    exact he (by simp [Function.uncurry, b, hx])
  have hi : Integrable (Function.uncurry b) (ν.prod μ) := hb.integrable_of_hasCompactSupport hs
  have ht (q : LeftQuotient Γ) : (∫ x, CentralLift.translate q.out f x * k x ∂μ) *
      (ζ q.out : ℂ) = ∫ x, b q x ∂μ := by
    rw [← integral_mul_const, ← integral_mul_left_eq_self (μ := μ) (b q) q.out.val]
    apply integral_congr_ae
    filter_upwards with x
    change f (q.out.val * x) * k x * _ = _
    simp only [b, dualOrbit, inv_mul_cancel_left, mul_assoc]
  rw [average]
  simp_rw [ht]
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  simp only [b, kernelCoeff, integral_const_mul]

variable (dz : Measure Z) [Measure.IsMulRightInvariant dz]
  [MeasurableSpace (LeftQuotient Z)] {η : Measure (LeftQuotient Z)}

include hZ hζ hk cζ hν in
/-- The averaged pairing is an absolutely convergent integral against the
projected test on the quotient by the full central subgroup. -/
theorem average_pairing_quotient (hη : IsCompatible Z μ dz η) (f : C_c(H, ℂ)) :
    Integrable (fun y : LeftQuotient Z =>
      CentralLift.project dz ζ f y.out * kernelCoeff Γ ζ k ν y.out) η ∧
    average Γ ν ζ (fun z => ∫ x, CentralLift.translate z f x * k x ∂μ) =
      ∫ y : LeftQuotient Z, CentralLift.project dz ζ f y.out * kernelCoeff Γ ζ k ν y.out ∂η := by
  let a := fun x => f x * kernelCoeff Γ ζ k ν x
  have ha : Continuous a := f.continuous.mul (continuous_kernelCoeff Γ ζ k hZ hζ hk ν cζ)
  have hs : HasCompactSupport a := f.hasCompactSupport.mul_right
  have he : (fun y : LeftQuotient Z =>
      CentralLift.project dz ζ f y.out * kernelCoeff Γ ζ k ν y.out) =
      quotientAverage Z dz a := by
    funext y
    conv => rhs; rw [← Quotient.out_eq y, quotientAverage_mk]
    rw [CentralLift.project, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with z
    simp only [a, kernelCoeff_mul Γ ζ k hZ hζ hk ν hν, mul_assoc]
  rw [he, hη.integral_formula a ha hs]
  exact ⟨hη.averaging_integrable a ha hs, (average_pairing Γ ζ k hZ hζ hk ν cζ μ f).2⟩

include hZ hζ hk cζ hν in
theorem average_pairing_congr (hη : IsCompatible Z μ dz η) {f g : C_c(H, ℂ)}
    (he : CentralLift.project dz ζ f = CentralLift.project dz ζ g) :
    average Γ ν ζ (fun z => ∫ x, CentralLift.translate z f x * k x ∂μ) =
      average Γ ν ζ (fun z => ∫ x, CentralLift.translate z g x * k x ∂μ) := by
  rw [(average_pairing_quotient Γ ζ k hZ hζ hk ν hν cζ μ dz hη f).2,
    (average_pairing_quotient Γ ζ k hZ hζ hk ν hν cζ μ dz hη g).2, he]

end Langlands.TraceFormula.Ordinary.CentralProjection
