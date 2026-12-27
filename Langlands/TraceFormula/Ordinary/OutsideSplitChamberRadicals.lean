import Langlands.TraceFormula.Ordinary.OutsideSplitWeightVector
import Langlands.TraceFormula.Ordinary.OutsideDeterminantCoefficient

/-! # Ordered determinants for the split torus of SL₂ -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical Langlands.Global Langlands.GMFamily Langlands.Stabilization.Global
open Langlands.Stabilization.Local.WeightedCharacters
open Langlands.Endoscopy.Data Langlands.Endoscopy.Data.SL2EllipticTorus Langlands.Endoscopy.Parameter
open scoped Matrix.Norms.Operator RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open Chamber

private theorem closed_parametric (u : ℂ → ComplexGL 3) (i j : Fin 3)
    (hc : Continuous (fun a => (u a).val)) (he : ∀ a, (u a).val i j = 2 * a) :
    IsClosed (Set.range u) := by
  have h : Set.range u = {g | (u (g.val i j / 2)).val = g.val} := by
    ext g
    constructor
    · rintro ⟨a, rfl⟩
      simp [he, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)]
    · exact fun hg => ⟨_, Units.ext hg⟩
  rw [h]
  have hv : Continuous (fun g : ComplexGL 3 => g.val) := Units.continuous_val
  exact isClosed_eq (hc.comp ((hv.matrix_elem i j).div_const _)) hv

theorem upper_closed : IsClosed (upperRadical : Set (ComplexGL 3)) := by
  apply closed_parametric upper 1 2 _ (fun _ => rfl)
  change Continuous upperMatrix
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upperMatrix] <;> fun_prop

theorem lower_closed : IsClosed (lowerRadical : Set (ComplexGL 3)) := by
  apply closed_parametric lower 2 1 _ (fun _ => rfl)
  change Continuous lowerMatrix
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lowerMatrix] <;> fun_prop

/-- Opposite radical in the subsystem, trivial when the coroot is inactive. -/
def axisRadical (L : Submodule ℝ ℝ) (Q : Finset ℝ) : Subgroup (ComplexGL 3) :=
  if axisWeight ∈ activeWeights axisWeights L then radical (opp Q) else ⊥

theorem axisRadical_ambient (Q : Finset ℝ) : axisRadical ⊥ Q = radical (opp Q) := by
  simp [axisRadical, activeWeights, axisWeights_eq]

theorem axisRadical_closed (L : Submodule ℝ ℝ) (Q : Finset ℝ) :
    IsClosed (axisRadical L Q : Set (ComplexGL 3)) := by
  unfold axisRadical radical
  split
  · split
    · exact upper_closed
    · exact lower_closed
  · exact isClosed_singleton

variable {K : Type} [Field K] [NumberField K] {V : Finset (FinitePlace K)}

private def signedAxis (b : Bool) : signed axisWeights :=
  ⟨(b, axisWeight), Finset.mem_product.mpr ⟨Finset.mem_univ _, by simp [axisWeights_eq]⟩⟩

private theorem axis_span (p : (spectrum K).Family V) (v : Outside V)
    (L : Submodule ℝ ℝ) (Q : Finset ℝ) (B : Finset axis)
    (hb : axisWeight ∈ activeWeights axisWeights L → (axisWeight ∈ B ↔ 2 ∈ Q)) :
    Adjoint.weightSpan (Satake.signedTest (axisTest K) p v)
      {j | j.val ∈ oppositeSide (activeWeights axisWeights L) B} = matrixLie (axisRadical L Q) := by
  let A := Satake.signedTest (axisTest K) p v
  have hw (j : signed axisWeights) : j.val.2 = axisWeight := by
    have h := (Finset.mem_product.mp j.property).2
    exact Finset.mem_singleton.mp (axisWeights_eq ▸ h)
  unfold axisRadical
  split
  next h =>
    let b := decide ((2 : ℝ) ∈ Q)
    have he : {j : signed axisWeights | j.val ∈ oppositeSide (activeWeights axisWeights L) B} =
        {signedAxis b} := by
      ext j
      simp only [oppositeSide, Set.mem_ofPred_eq, hw j, h, true_and, hb h,
        Set.mem_singleton_iff, Subtype.ext_iff, Prod.ext_iff, signedAxis, b]
      cases j.val.1 <;> simp
    rw [he]
    have heq : Adjoint.weightSpan A {signedAxis b} = (A (signedAxis b)).space := by
      simp [Adjoint.weightSpan]
    rw [heq]
    by_cases hQ : 2 ∈ Q
    · simp only [radical, two_mem_opp, hQ, not_true_eq_false, ↓reduceIte, lie_lowerRadical,
        b, decide_true]
      rfl
    · simp only [radical, two_mem_opp, hQ, not_false_eq_true, ↓reduceIte, lie_upperRadical,
        b, decide_false]
      change adjointWeight positive.G _ (positive.α⁻¹)⁻¹ = _
      rw [show (positive.α⁻¹)⁻¹ = positive.α from MonoidHom.ext fun z => inv_inv (positive.α z)]
  next h =>
    have he : {j : signed axisWeights | j.val ∈ oppositeSide (activeWeights axisWeights L) B} = ∅ := by
      ext j
      simp [oppositeSide, hw j, h]
    rw [he, show Adjoint.weightSpan A ∅ = ⊥ by simp [Adjoint.weightSpan]]
    symm
    refine eq_bot_iff.mpr ?_
    rintro X ⟨c, hc, _, hd⟩
    rw [show c = fun _ => 1 from funext fun t => hc t] at hd
    exact (Submodule.mem_bot ℂ).mpr (hd.unique (hasDerivAt_const _ _))

/-- For the ordered pair of a chamber and its opposite both subgroups are the opposite radical. -/
def axisRadicals (p : (spectrum K).Family V) (L : Submodule ℝ ℝ) :
    Satake.ChamberRadicals roots rootScale L (axisTest K) p := fun Q _ v =>
  { first := axisRadical L Q
    second := axisRadical L Q
    closedFirst := axisRadical_closed L Q
    closedSecond := axisRadical_closed L Q
    lieFirst := axis_span p v L Q _ (fun h => by
      simp only [Finset.mem_sdiff, h, true_and, not_not, axisWeight_mem])
    lieSecond := axis_span p v L Q _ (fun _ => axisWeight_mem Q) }

theorem determinant_normalizing (χ : HeckeCharacter K) (h : ramified χ ⊆ V)
    (hu : χ.IsUnitary) {L : Submodule ℝ ℝ} (hL : L ∈ leviSpaces roots axis) :
    Satake.determinantCoefficient (axisTwist (family χ V h)) (axisTest_injective K)
      (axisRadicals (family χ V h) L) = normalizingCoefficient χ h L := by
  rw [Satake.determinantCoefficient_eq root_set axis_levi upper_chamber rootScale_pos (axis_order χ h)
    hL (axisTest_star _) (unitary χ h hu), distinct_normalizing χ h hL]

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
