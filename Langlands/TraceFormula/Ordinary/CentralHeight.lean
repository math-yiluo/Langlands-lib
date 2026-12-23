import Langlands.TraceFormula.Ordinary.DiscreteComponent
import Langlands.Global.AdelicCharacterLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Vanishing of adelic heights on a central group of finite covolume -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary.CentralHeight

open CentralFibre

variable {Z : Type*} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
  (Γ : Subgroup Z) [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  (dq : Measure (LeftQuotient Γ)) [IsProbabilityMeasure dq]
  (hr : ∀ z, MeasurePreserving (rightTranslate Γ z) dq dq)

include hr in
/-- A continuous real logarithm killing a subgroup of finite covolume is zero. -/
theorem log_zero (p : Z → ℝ) (hp : Continuous p) (hm : ∀ x y, p (x * y) = p x + p y)
    (hΓ : ∀ b : Γ, p b.val = 0) (z : Z) : p z = 0 := by
  let d := descend Γ p (fun b x => by rw [hm, hΓ, zero_add])
  have hd : Continuous d :=
    (leftQuotient_isOpenQuotientMap Γ).isQuotientMap.continuous_iff.mpr hp
  let a := fun q => Real.arctan (d q)
  have ha : Integrable a dq := by
    refine (integrable_const (Real.pi / 2)).mono'
      (Real.continuous_arctan.comp hd).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have le (g : Z) : p g ≤ 0 := by
    by_contra! hg
    let r := rightTranslate Γ g
    have pos (q : LeftQuotient Γ) : 0 < a (r q) - a q := by
      refine sub_pos.mpr (Real.arctan_strictMono ?_)
      induction q using Quotient.inductionOn with
      | _ x =>
        change p x < p (x * g)
        rw [hm]
        exact lt_add_of_pos_right _ hg
    have har : Integrable (fun q => a (r q)) dq := (hr g).integrable_comp_of_integrable ha
    have hzero : (∫ q, a (r q) - a q ∂dq) = 0 := by
      rw [integral_sub har ha,
        (hr g).integral_comp r.toMeasurableEquiv.measurableEmbedding a, sub_self]
    have he := (integral_eq_zero_iff_of_nonneg (f := fun q => a (r q) - a q)
      (fun q => (pos q).le) (har.sub ha)).mp hzero
    obtain ⟨q, hq⟩ := he.exists
    exact (pos q).ne' hq
  have h1 : p 1 = 0 := hΓ 1
  have hi := hm z z⁻¹
  rw [mul_inv_cancel, h1] at hi
  exact le_antisymm (le z) (by linarith [le z⁻¹])

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (A : CentralDatum F G) (φ : Z →* A.Z) (hc : Continuous φ)
  (hp : ∀ b : Γ, (φ b.val).val ∈ rationalSubgroup F G)

include hr hc hp in
theorem norm_one (z : Z) : (φ z).val ∈ normOneSubgroup F G := by
  apply (characterLog_eq_zero_iff F G _).mp
  apply AddMonoidHom.ext
  intro χ
  refine log_zero Γ dq hr (fun x => characterLog F G (φ x).val χ)
    ((continuous_characterLog_eval F G χ).comp (continuous_subtype_val.comp hc)) ?_ ?_ z
  · intro x y
    rw [map_mul, Subgroup.coe_mul, characterLog_mul]
    rfl
  · intro b
    rw [(characterLog_eq_zero_iff F G _).mpr (rationalSubgroup_le_normOneSubgroup F G (hp b))]
    rfl

/-- Factor a central map that is rational on the lattice through the norm-one kernel. -/
def toKernel : Z →* kernel A.Z where
  toFun z := ⟨⟨(φ z).val, norm_one Γ dq hr A φ hc hp z⟩, (φ z).property⟩
  map_one' := Subtype.ext (Subtype.ext (congrArg (fun u : A.Z => u.val) φ.map_one))
  map_mul' x y := Subtype.ext (Subtype.ext (congrArg (fun u : A.Z => u.val) (φ.map_mul x y)))

@[simp] theorem inclusion_toKernel (z : Z) :
    inclusion A.Z (toKernel Γ dq hr A φ hc hp z) = φ z := rfl

theorem continuous_toKernel : Continuous (toKernel Γ dq hr A φ hc hp) :=
  ((continuous_subtype_val.comp hc).subtype_mk _).subtype_mk _

theorem principal_toKernel (b : Γ) : toKernel Γ dq hr A φ hc hp b.val ∈ A.principal := by
  obtain ⟨x, hx⟩ := hp b
  exact ⟨x, Subtype.ext hx⟩

end Langlands.TraceFormula.Ordinary.CentralHeight
