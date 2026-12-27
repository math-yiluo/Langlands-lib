import Langlands.TraceFormula.Ordinary.OutsideClassProducts
import Langlands.TraceFormula.Ordinary.OutsideSplitChamberRadicals
import Langlands.TraceFormula.Ordinary.OutsideSplitRealization

/-! # Scalar outside coefficients on the split torus families of SL₂ -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical Langlands.Global Langlands.Global.CompletionPadic Langlands.GMFamily
open Langlands.LocalFactor.PadicAbelian Langlands.Stabilization.Global
open Langlands.Stabilization.Spectral
open Langlands.Endoscopy.Data Langlands.Endoscopy.Data.SL2EllipticTorus Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Local.WeightedCharacters Langlands.TraceFormula.TwistedDiscrete
open scoped Matrix.Norms.Operator RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open OutsideSplitting OutsideEstimate

variable {K : Type} [Field K] [NumberField K] {V T : Finset (FinitePlace K)}
  {L : Submodule ℝ ℝ}

theorem axisTwist_unitary (p : (spectrum K).Family V) (t : StrongDual ℝ axis) (v : Outside V) :
    star ((axisTwist p v).twist t).val = ((axisTwist p v).twist t).val⁻¹ := by
  let z := twistAt v.val (t axisWeight)
  have hn : ‖(z : ℂ)‖ = 1 := HeckeCharacter.unitaryNormPower_isUnitary K (t axisWeight) _
  have hz : star z = z⁻¹ := by
    apply Units.ext
    rw [Units.coe_star, Units.val_inv_eq_inv_val]
    exact (Complex.inv_eq_conj hn).symm
  change star (fixed z).val = (fixed z).val⁻¹
  rw [fixed_val, star_torus, hz, map_inv]

theorem axisTwist_class (p : (spectrum K).Family V) (t : StrongDual ℝ axis)
    (v : Outside V) (z : ℂˣ) :
    Satake.twistClass ((axisTwist p v).twist t) (axisTwist_unitary p t v) (parameter z) =
      parameter (z * twistAt v.val (t axisWeight)) := by
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  change torus z * (fixed (twistAt v.val (t axisWeight))).val = torus (z * twistAt v.val (t axisWeight))
  rw [fixed_val, map_mul]

def axisLevis (p : (spectrum K).Family V) : Satake.LeviRadicals roots rootScale (axisTest K) p :=
  fun M _ => axisRadicals p M

/-- The scalar obtained from the ordered determinants of the given torus classes. -/
def axisOutside (p : (spectrum K).Family V) :=
  Satake.classValue (axisTwist p) (axisTest_injective K) (axisLevis p) p

def axisFinite (p : (spectrum K).Family V) (h : Disjoint T V) :=
  Satake.finiteClassValue (axisTwist p) (axisTest_injective K) (axisLevis p) h p

private theorem axisRebase (p q : (spectrum K).Family V) :
    (fun v => (axisTwist p v).rebase q) = axisTwist q ∧
    Satake.rebaseRadicals (axisLevis p) q = axisLevis q :=
  ⟨funext fun _ => rfl, funext fun _ => funext fun _ => funext fun _ =>
    funext fun _ => funext fun _ => rfl⟩

private theorem axisValue_rebase (p q : (spectrum K).Family V) :
    Satake.classValue (axisTwist p) (axisTest_injective K) (axisLevis p) q = axisOutside q := by
  funext L
  unfold axisOutside Satake.classValue
  rw [(axisRebase p q).1, (axisRebase p q).2, (axisRebase q q).1, (axisRebase q q).2]

private theorem axisFinite_rebase (p q : (spectrum K).Family V) (d : Disjoint T V) :
    Satake.finiteClassValue (axisTwist p) (axisTest_injective K) (axisLevis p) d q =
      axisFinite q d := by
  funext L
  unfold axisFinite Satake.finiteClassValue
  rw [(axisRebase p q).1, (axisRebase p q).2, (axisRebase q q).1, (axisRebase q q).2]

private theorem axisRestrict (p : (spectrum K).Family V) (i : V ⊆ T) :
    Satake.restrictTwists (axisTwist p) i = axisTwist (p.restrict i) ∧
    Satake.restrictRadicals (axisLevis p) i = axisLevis (p.restrict i) :=
  ⟨funext fun _ => rfl, funext fun _ => funext fun _ => funext fun _ =>
    funext fun _ => funext fun _ => rfl⟩

variable (χ : HeckeCharacter K) (h : ramified χ ⊆ V)

theorem axisTranslated_eq (t : StrongDual ℝ axis) :
    Satake.translated (axisTwist (family χ V h)) t (axisTwist_unitary _ t) =
      twistedFamily χ h (t axisWeight) := by
  apply family_unique
  intro v hv x
  have he : (Satake.translated (axisTwist (family χ V h)) t (axisTwist_unitary _ t)).value v hv =
      (twistedFamily χ h (t axisWeight)).value v hv :=
    axisTwist_class (family χ V h) t ⟨v,hv⟩
      (χ.finiteComponent v (uniformizerUnit (topologicalData v)))
  rw [he]
  exact eval_family _ _ _ _ _

theorem realizes_translated (t : StrongDual ℝ axis) :
    AdelicLevels.Realizes (awayCharacter (twist χ (t axisWeight)) (twist_good χ h (t axisWeight)))
      (Satake.translated (axisTwist (family χ V h)) t (axisTwist_unitary _ t)) := by
  rw [axisTranslated_eq]
  exact realizes _ _

theorem axisOutside_twist (hu : χ.IsUnitary) (hL : L ∈ leviSpaces roots axis)
    (x : ↥(axis ⊓ Lᗮ)) :
    axisOutside (twistedFamily χ h x) L = normalizingCoefficient χ h L x := by
  let p := family χ V h
  let y : axis := ⟨x.val,x.property.1⟩
  have he : innerSL ℝ y axisWeight = x.val := by
    change ⟪x.val, axisWeight.val⟫ = x.val
    simp [axisWeight_val]
  have eq := congrFun (Satake.classValue_translated (axisTwist p) (axisTest_injective K)
    (axisLevis p) y (axisTwist_unitary _ _)) L
  rw [axisTranslated_eq, he, axisValue_rebase] at eq
  refine eq.trans ?_
  change values axis (Satake.determinants (axisTwist p) (axisTest_injective K) (axisLevis p)) x L = _
  rw [values_self, Satake.determinants, dite_eq_left hL]
  exact congrFun (determinant_normalizing χ h hu hL) x

theorem axisOutside_of_realizes (hu : χ.IsUnitary) (hL : L ∈ leviSpaces roots axis)
    (x : ↥(axis ⊓ Lᗮ)) {q : (spectrum K).Family V}
    (hq : AdelicLevels.Realizes (awayCharacter (twist χ x) (twist_good χ h x)) q) :
    axisOutside q L = normalizingCoefficient χ h L x := by
  rw [(realizes_iff _ _ q).mp hq]
  exact axisOutside_twist χ h hu hL x

theorem axisOutside_estimate (hu : χ.IsUnitary) (hL : L ∈ leviSpaces roots axis) :
    AnalyticEstimate (fun x : ↥(axis ⊓ Lᗮ) => axisOutside (twistedFamily χ h x) L) := by
  simp only [axisOutside_twist χ h hu hL]
  exact normalizing_estimate χ h hL

theorem axisOutside_split (hu : χ.IsUnitary) (hL : L ∈ leviSpaces roots axis)
    (i : V ⊆ T) (x : ℝ) :
    axisOutside (twistedFamily χ h x) L = convolution (subsystem roots L) axis
      (axisOutside ((twistedFamily χ h x).restrict i))
      (axisFinite (twistedFamily χ h x) (show Disjoint (T \ V) V from
        Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp hv).2)) := by
  let t := innerSL ℝ (⟨x, Submodule.mem_top⟩ : axis)
  have he : t axisWeight = x := by
    change ⟪x, axisWeight.val⟫ = x
    simp [axisWeight_val]
  have eq := Satake.classValue_split root_set axis_levi upper_chamber rootScale_pos (axis_order χ h)
    (axisTest_star _) (unitary χ h hu) (axisTwist _) (axisTest_injective K) (axisLevis _) t
    (axisTwist_unitary _ t) hL i
  rw [axisTranslated_eq, he, (axisRestrict _ i).1, (axisRestrict _ i).2,
    axisValue_rebase, axisValue_rebase, axisFinite_rebase] at eq
  exact eq

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
