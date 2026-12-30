import Langlands.TraceFormula.Ordinary.HeightModel
import Langlands.TraceFormula.Ordinary.PictureBlocks
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Action coefficients as integrals of height characters -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4000000

open MeasureTheory Langlands.Global.AdelicGroupPoints
open scoped Classical InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily.HeightModel

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar OutsideData.normed OutsideData.inner

universe v w

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N M K : S.Levi} {A : SectionFamily.{v,w} C N}
  {h : M ≤ N} {π : (C.component M).unrestricted t} (X : A.HeightModel h π)

local notation "H" => normOneSubgroup F (GlobalInput.G (LeviInputs.group B N))
local notation "R" => A.model M h π

/-- The amplitude uses only the untwisted section functions. -/
def amplitude (g : H) (x y : (R 1).sections) (s : H) : ℂ :=
  ⟪(R 1).eval x s, (R 1).eval y (s * g)⟫_ℂ

theorem integrable_amplitude (g : H) (x y : (R 1).sections) :
    Integrable (amplitude g x y) X.dk := by
  have hi := (X.norm 1).integrable_inner x ⟨_, (R 1).stable g y⟩
  simp only [InducingSections.translate] at hi
  exact hi

theorem action_eq (g : H) (x y : (R 1).sections) (η : L.RelativeTwists h) :
    ⟪X.unitary η x.val, (R η).ρ g (X.unitary η y.val)⟫_ℂ =
      ∫ s, (η (X.height (s * g)) : ℂ) * amplitude g x y s ∂X.dk := by
  rw [X.unitary_apply, X.unitary_apply,
    (X.norm η).inner_eq _ ⟨_, (R η).stable g (X.twist η y)⟩]
  apply integral_congr_ae
  filter_upwards [X.support] with s hs
  rw [X.compact_twist η x s hs, InducingSections.translate, X.eval_twist, inner_smul_right]
  rfl

/-- First apply dominated convergence on the space of continuous phases
on the norm-one group, then pull back along the height. -/
theorem continuous_action (g : H) (x y : (R 1).sections) : Continuous (fun η =>
    ⟪X.unitary η x.val, (R η).ρ g (X.unitary η y.val)⟫_ℂ) := by
  simp_rw [X.action_eq]
  have hi := X.integrable_amplitude g x y
  have hc : Continuous (fun u : C(H, Circle) =>
      ∫ s, (u s : ℂ) * amplitude g x y s ∂X.dk) := by
    refine continuous_of_dominated (bound := fun s => ‖amplitude g x y s‖)
      (fun u => ?_) (fun u => ?_) hi.norm ?_
    · exact (continuous_subtype_val.comp u.continuous).aestronglyMeasurable.mul
        hi.aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun s => by simp
    · exact Filter.Eventually.of_forall fun s =>
        (continuous_subtype_val.comp (continuous_eval_const s)).mul continuous_const
  let e : C(H, L.relativeHeights h) :=
    X.height.comp ⟨fun s => s * g, continuous_id.mul_const g⟩
  exact hc.comp (e.continuous_precomp.comp
    (ContinuousMonoidHom.isInducing_toContinuousMap (L.relativeHeights h) Circle).continuous)

variable {i : M ≤ K} {k : K ≤ N} {σ : C.Spherical M}

/-- Only the weight entries on reference sections still need estimates. -/
def bounds (Y : A.HeightModel (i.trans k) ⟨σ.val.val, σ.val.property.1⟩)
    (W : A.LocalWeights) (D : OutsideData C)
    (hw : ∀ a b : (A.selected M (i.trans k) σ.val 1).sections,
      ControlledScalar (D.parameter (i.trans k)) (fun η => ⟪Y.unitary η a.val,
        W M (i.trans k) i k σ η (Y.unitary η b.val)⟫_ℂ)) : PictureBounds W D i k σ where
  picture := Y.picture
  separable := Y.separable
  action g x y := (Y.continuous_action g x y).measurable
  entries := hw

end Langlands.TraceFormula.Ordinary.LeviInputs.Level.SectionFamily.HeightModel
