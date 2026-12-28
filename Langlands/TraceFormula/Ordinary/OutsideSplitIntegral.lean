import Langlands.TraceFormula.Ordinary.OutsideSplitTest

/-! # Integrating the change of places on a split torus orbit -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.GMFamily Classical
open scoped CategoryTheory.MonObj RealInnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
open OutsideSplitting OutsideEstimate

universe w
variable {K : Type} [Field K] [NumberField K] {V T : Finset (FinitePlace K)}
  {L M B : Submodule ℝ ℝ} (χ : HeckeCharacter K)

private theorem axisData (p q : (spectrum K).Family V) :
    (fun v => (axisTwist p v).rebase q) = axisTwist q ∧
    Satake.rebaseRadicals (axisLevis p) q = axisLevis q :=
  ⟨funext fun _ => rfl, funext fun _ => funext fun _ => funext fun _ =>
    funext fun _ => funext fun _ => rfl⟩

private theorem axisData_value (p q : (spectrum K).Family V) :
    Satake.classValue (axisTwist p) (axisTest_injective K) (axisLevis p) q = axisOutside q := by
  funext M
  unfold axisOutside Satake.classValue
  rw [(axisData p q).1, (axisData p q).2, (axisData q q).1, (axisData q q).2]

private theorem axisData_finite (p q : (spectrum K).Family V) (d : Disjoint T V) :
    Satake.finiteClassValue (axisTwist p) (axisTest_injective K) (axisLevis p) d q =
      axisFinite q d := by
  funext M
  unfold axisFinite Satake.finiteClassValue
  rw [(axisData p q).1, (axisData p q).2, (axisData q q).1, (axisData q q).2]

theorem outsideAt_values (h : ramified χ ⊆ V) (x : ℝ) :
    outsideAt χ V x = values axis (Satake.determinants (axisTwist (family χ V h))
      (axisTest_injective K) (axisLevis (family χ V h))) x := by
  let y : axis := ⟨x, Submodule.mem_top⟩
  have he : innerSL ℝ y axisWeight = x := by
    change ⟪x, axisWeight.val⟫ = x
    simp [axisWeight_val]
  have eq := Satake.classValue_translated (axisTwist (family χ V h)) (axisTest_injective K)
    (axisLevis _) y (axisTwist_unitary _ _)
  rw [axisTranslated_eq, he, axisData_value] at eq
  rw [outsideAt, dite_eq_left h]
  exact eq

theorem correctionAt_values (h : ramified χ ⊆ V) (T : Finset (FinitePlace K)) (x : ℝ) :
    correctionAt χ V T x = values axis (Satake.finiteDeterminants (axisTwist (family χ V h))
      (axisTest_injective K) (axisLevis (family χ V h)) (show Disjoint (T \ V) V from
        Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp hv).2)) x := by
  let y : axis := ⟨x, Submodule.mem_top⟩
  have he : innerSL ℝ y axisWeight = x := by
    change ⟪x, axisWeight.val⟫ = x
    simp [axisWeight_val]
  have eq := Satake.finiteClassValue_translated (axisTwist (family χ V h)) (axisTest_injective K)
    (axisLevis _) y (axisTwist_unitary _ _) (show Disjoint (T \ V) V from
      Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp hv).2)
  rw [axisTranslated_eq, he, axisData_finite] at eq
  rw [correctionAt, dite_eq_left h]
  exact eq

/-- Contribution of a pair of Levi spaces when moving the places in `T \ V` inside. -/
def changeTerm (V T : Finset (FinitePlace K)) (L M B : Submodule ℝ ℝ) (x : ↥(axis ⊓ Lᗮ)) : ℂ :=
  (dCoeff (subsystem roots L) axis M B : ℂ) * outsideAt χ T x.val M * correctionAt χ V T x.val B

theorem changeTerm_estimate (hu : χ.IsUnitary) (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis)
    (hm : M ∈ leviSpaces (subsystem roots L) axis) (hb : B ∈ leviSpaces (subsystem roots L) axis) :
    AnalyticEstimate (changeTerm χ V T L M B) := by
  by_cases h : ramified χ ⊆ V
  · obtain ⟨-, -, hc⟩ := subsystem_geometry root_set axis_levi hL
    obtain ⟨hm', hlm⟩ := subsystem_levi root_set axis_levi hL hm
    obtain ⟨hb', hlb⟩ := subsystem_levi root_set axis_levi hL hb
    unfold changeTerm
    simp only [outsideAt_values χ (h.trans i), correctionAt_values χ h, values, dCoeff, hc]
    refine estimate_summand (inf_le_inf_left _ (Submodule.orthogonal_le hlm))
      (inf_le_inf_left _ (Submodule.orthogonal_le hlb)) (fun _ => ⟨?_, ?_⟩)
    · rw [Satake.determinants_eq root_set axis_levi upper_chamber rootScale_pos
        (axis_order χ (h.trans i)) (axisTest_star _) (unitary χ (h.trans i) hu) _ _ _ hm',
        distinct_normalizing χ (h.trans i) hm']
      exact normalizing_estimate χ (h.trans i) hm'
    · exact Satake.finiteDeterminants_estimate root_set axis_levi upper_chamber rootScale_pos
        (axisTest_star _) (unitary χ h hu) _ _ _ _ hb'
  · unfold changeTerm
    simp only [correctionAt, dite_eq_right h, Pi.zero_apply, mul_zero]
    exact AnalyticEstimate.zero

/-- Pair the zero-extended outside coefficient with the full torus test along the orbit. -/
def testIntegral (V : Finset (FinitePlace K)) (L : Submodule ℝ ℝ)
    (f : AdelicGroupPoints K (group K) → ℂ) (ν : Measure ↥(axis ⊓ Lᗮ)) : ℂ :=
  ∫ x : ↥(axis ⊓ Lᗮ), outsideAt χ V x.val L * testTransform χ f x.val ∂ν

variable (D : DiscreteComponent.{w} K (group K)) {t : ℝ}
  {π : UnitaryClass.{0,0} (normOneSubgroup K (group K))} (hp : π ∈ D.support t)
  {f : AdelicGroupPoints K (group K) → ℂ}
local notation "ψ" => discreteCharacter π (occurs_main D hp)

include hp in
theorem integrable_changeTerm (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis)
    (hm : M ∈ leviSpaces (subsystem roots L) axis) (hb : B ∈ leviSpaces (subsystem roots L) axis)
    (hf : IsAdelicSmoothFunction K (group K) f) (hk : HasCompactSupport f)
    (ν : Measure ↥(axis ⊓ Lᗮ)) [ν.IsAddHaarMeasure] :
    Integrable (fun x => changeTerm ψ V T L M B x * testTransform ψ f x.val) ν := by
  simp_rw [testTransform_eq]
  exact integrable_heightPairing (heightChart K) (reductive K) D.data.induction.hsmooth
    (changeTerm_estimate ψ (discreteCharacter_unitary π (occurs_main D hp)) i hL hm hb) ν hf hk
    (bounded_discreteCharacter π (occurs_main D hp)) (fun x => frequency x.val)
    (by unfold frequency; fun_prop) (by positivity : 0 ≤ 2 * Real.pi) (fun x => frequency_bound x.val)

include hp in
theorem testIntegral_split (i : V ⊆ T) (hL : L ∈ leviSpaces roots axis)
    (hf : IsAdelicSmoothFunction K (group K) f) (hk : HasCompactSupport f)
    (ν : Measure ↥(axis ⊓ Lᗮ)) [ν.IsAddHaarMeasure] :
    testIntegral ψ V L f ν = ∑ M ∈ leviSpaces (subsystem roots L) axis,
      ∑ B ∈ leviSpaces (subsystem roots L) axis,
        ∫ x, changeTerm ψ V T L M B x * testTransform ψ f x.val ∂ν := by
  let S := leviSpaces (subsystem roots L) axis
  let g := fun M B x => changeTerm ψ V T L M B x * testTransform ψ f x.val
  have hg : ∀ M ∈ S, ∀ B ∈ S, Integrable (g M B) ν :=
    fun _ hm _ hb => integrable_changeTerm D hp i hL hm hb hf hk ν
  calc
    _ = ∫ x, ∑ M ∈ S, ∑ B ∈ S, g M B x ∂ν := by
      apply integral_congr_ae
      filter_upwards with x
      rw [outsideAt_split ψ (discreteCharacter_unitary π (occurs_main D hp)) hL i]
      simp only [OutsideSplitting.convolution, Finset.sum_mul, S, g, changeTerm]
    _ = _ := by
      rw [integral_finsetSum S (fun M hm => integrable_finsetSum S (hg M hm))]
      exact Finset.sum_congr rfl fun M hm => integral_finsetSum S (hg M hm)

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual
