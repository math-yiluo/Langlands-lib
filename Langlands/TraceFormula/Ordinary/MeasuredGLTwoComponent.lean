import Langlands.TraceFormula.Ordinary.MeasuredGLTwoProjection
import Langlands.TraceFormula.Ordinary.NormalizedHaar

/-! # The ordinary rational GL₂ component with the height-fibre measure -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary.MeasuredGLTwo

open TwistedDiscrete TwistedDiscrete.ProperLevi CentralFibre

private theorem action_central {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)
    (θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G)
    {z : AdelicGroupPoints F G} (hz : z ∈ Subgroup.center (AdelicGroupPoints F G)) :
    LeviHeight.action X θ z = LeviHeight.action X θ 1 := by
  have ha : adjoint θ z = adjoint θ 1 := by
    ext x
    rw [adjoint_apply, adjoint_apply, ← Subgroup.mem_center_iff.mp hz (θ x)]
    simp
  have hi : LeviHeight.IsAction X θ z = LeviHeight.IsAction X θ 1 := by
    funext B
    unfold LeviHeight.IsAction
    rw [ha]
  unfold LeviHeight.action
  rw [hi]

local notation "Γ" => AdelicGroupPoints.rationalSubgroup ℚ GLTwo.G
local notation "H" => AdelicGroupPoints ℚ GLTwo.G
local notation "w" => GLTwoTransfer.exchange

variable (hF : GLTwoFamilyStatement.{0}) {n : ℕ}
    (e : RealCharacterDual ℚ GLTwo.G ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : LeviHeightActionStatement) (hC : GLTwoCoefficientStatement)

local notation "P₀" => parabolics hF e
local notation "L₀" => ProperFamily.levi (parabolics hF e) ()

include hA hC in
/-- The exchange cannot be represented by a central element, since central
conjugation has the same height action as the identity. -/
theorem central_in_diagonal {z : H} (hr : z ∈ Γ) (hc : z ∈ Subgroup.center H) :
    z ∈ (L₀).MF := by
  have hn : z ∈ rationalNormalizer Γ (L₀).MF := by
    refine mem_rationalNormalizer_iff.mpr ⟨fun x => ?_, hr⟩
    rw [← Subgroup.mem_center_iff.mp hc x, mul_inv_cancel_right]
  have hcases : z ∈ (L₀).MF ∨ z * (w)⁻¹ ∈ (L₀).MF := by
    rw [diagonal] at hn ⊢
    exact (Classical.choose_spec hF).2.2.1 z hn
  rcases hcases with h | h
  · exact h
  have ha : (L₀).act z = (L₀).act 1 :=
    action_central ((P₀).P ()) (MulEquiv.refl H) hc
  have hw : (L₀).act z = (L₀).act w := by
    simpa only [inv_mul_cancel_right] using (L₀).act_mul w (z * (w)⁻¹) h
  have hd : (L₀).det w = (L₀).det 1 :=
    quotientDet_congr _ (by rw [← hw, ha]) _ _
  have he := exchange_calculation hF e hA hC
  have hw' : (L₀).det w = -2 := he.2.2.2.choose_spec.1
  rw [hd, he.2.2.1] at hw'
  norm_num at hw'

attribute [local instance] CentralDatum.invariant CentralDatum.finite

variable (frame : ArchCartanFrame ℚ GLTwo.G (borels hF).D.hsmooth)
    (A : CentralDatum ℚ GLTwo.G) (ha : ∀ z : A.principal, A.onKernel z.val = 1)
    [MeasurableSpace (LeftQuotient A.principal)] [BorelSpace (LeftQuotient A.principal)]
    (dq : Measure (LeftQuotient A.principal)) [IsProbabilityMeasure dq]
    (hr : ∀ z, MeasurePreserving (rightTranslate A.principal z) dq dq)
    [MeasurableSpace (LeftQuotient (kernel A.Z))] (dbar : Measure (LeftQuotient (kernel A.Z)))
    (hbar : IsCompatible (kernel A.Z) (ordinaryDatum.fibreHaar (borels hF).D.hG e) A.dz dbar)

/-- A component at the normalized height-fibre Haar measure, with the principal
subgroup inclusion in the proper Levi deduced from the Weyl calculation. -/
def component : DiscreteComponent.{0} ℚ GLTwo.G where
  data := data hF e hA hC frame
  A := A
  automorphic := ha
  in_levi := by
    rintro ⟨⟩ z
    have hz : z.val.val ∈ rationalNormOneSubgroup ℚ GLTwo.G := z.property
    exact central_in_diagonal hF e hA hC
      (rationalNormOneSubgroupInclusion ℚ GLTwo.G ⟨z.val.val, hz⟩).property
      (A.central z.val.property)
  dg := ordinaryDatum.fibreHaar (borels hF).D.hG e
  dq := dq
  right := hr
  dbar := dbar
  compatible := hbar

local notation "D₀" => data hF e hA hC frame
local notation "j₀" => exchangeIndex hF e hA hC frame
local notation "C₀" => component hF e hA hC frame A ha dq hr dbar hbar
local notation "dn" =>
  ordinaryDatum.fibreHaar (InductionData.hG (GLTwoBorels.D (borels hF))) e

/-- The discrete distribution of this component on any estimated lift
of the test's adelic extension. -/
theorem component_discreteAt (t : ℝ) (L : A.Level) (f : L.space)
    (he : (C₀).Estimated t (L.lift f)) (g : A.D.normOne) (hg : (C₀).Estimated t g)
    (hl : A.project g = extend L.V A.Z L.K A.ζ f.val) :
    (C₀).discreteAt t L f =
      (mainTerm (borels hF).D.hG).projected ((D₀).atRadius t) A.principal A.onKernel dn g.val dq +
      1 / 4 * ((D₀).terms.properTerm j₀).projected
        ((D₀).atRadius t) A.principal A.onKernel dn g.val dq :=
  discreteAt_lift hF e hA hC frame C₀ rfl t L f he g hg hl

end Langlands.TraceFormula.Ordinary.MeasuredGLTwo
