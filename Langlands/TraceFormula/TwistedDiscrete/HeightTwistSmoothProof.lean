import Langlands.TraceFormula.TwistedDiscrete.HeightTwistSmoothStatement
import Langlands.Global.AdelicNormOneTangentFlow
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Smooth height twists in exponential coordinates -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.LinearLieGroup
open scoped Manifold ContDiff CategoryTheory.MonObj Matrix.Norms.Operator

namespace Langlands.TraceFormula.TwistedDiscrete

/-- In exponential coordinates an additive height is linear, since each coordinate
agrees with its derivative at zero on every line. Thus even an algebraic linear form
on the height space gives a smooth function on the group. -/
private theorem contMDiff_linearForm_height
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
    {K : Subgroup Aˣ} {L : Submodule ℝ A} (h : IsExpLieAlgebra K L)
    {X : Type*} [AddCommGroup X] (H : K → (X →+ ℝ)) (p : (X →+ ℝ) →ₗ[ℝ] ℝ)
    (hmul : ∀ a b, H (a * b) = H a + H b) :
    letI := h.chartedSpace
    (∀ χ, ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, ℝ) ∞ (fun a => H a χ)) →
      ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, ℝ) ∞ (fun a => p (H a)) := by
  let := h.chartedSpace
  intro hs
  let f (χ : X) (Y : L) := H (h.expG Y) χ
  have he (χ : X) (Y : L) : H (h.expG Y) χ = fderiv ℝ (f χ) 0 Y := by
    have hf : ContDiff ℝ ∞ (f χ) := contMDiff_iff_contDiff.mp ((hs χ).comp h.contMDiff_expG)
    let c : ℝ →+ ℝ := AddMonoidHom.mk' (fun t : ℝ => f χ (t • Y)) fun s t => by
      simp only [f, h.expG_add_smul, hmul, AddMonoidHom.add_apply]
    have hc : Continuous c := hf.continuous.comp (continuous_id.smul continuous_const)
    have hd : HasDerivAt (fun t => c t) (fderiv ℝ (f χ) 0 Y) 0 := by
      simpa only [HasLineDerivAt, zero_add, c, AddMonoidHom.mk'_apply] using!
        ((hf.differentiable (by simp) 0).hasFDerivAt.hasLineDerivAt Y)
    have h1 : c 1 = fderiv ℝ (f χ) 0 Y :=
      (c.toRealLinearMap hc).hasFDerivAt.hasDerivAt.unique hd
    simpa only [c, AddMonoidHom.mk'_apply, one_smul] using h1
  let D : L →ₗ[ℝ] (X →+ ℝ) :=
    { toFun := fun Y => H (h.expG Y)
      map_add' := fun Y Z => by
        ext χ
        simp only [AddMonoidHom.add_apply, he, map_add]
      map_smul' := fun t Y => by
        ext χ
        change H (h.expG (t • Y)) χ = t • H (h.expG Y) χ
        rw [he, he, map_smul] }
  intro a
  rw [h.contMDiffAt_iff_expG]
  simp only [hmul, map_add]
  exact (contDiff_const.add (p.comp D).toContinuousLinearMap.contDiff).contDiffAt

/-- Every canonical unitary height twist restricts to a smooth function in the
archimedean atlas of the specified relative dimension. -/
theorem canonicalHeightTwistSmooth : CanonicalHeightTwistSmoothStatement := by
  classical
  intro F _ _ G _ _ d hsmooth p
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  obtain ⟨N, ρ, hρ, -⟩ := InfinitePlaceGroupPoints.exists_closedMatrixRealization_of_finiteType G
    inferInstance inferInstance
  have hR := isClosedLinearRealization_matrixRealization_of_smooth F G hsmooth ρ hρ
  let e := hR.rangeEquiv
  let H (a : (matrixRealization F G ρ).range) := characterLog F G (ofInfinite F G (e.symm a))
  have hs : ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℝ) ∞
      (fun y => p (characterLog F G (ofInfinite F G y))) := by
    apply (hR.contMDiff_iff_comp_symm _).mpr
    refine contMDiff_linearForm_height hR.isExpLieAlgebra
      (X := Langlands.GroupScheme.rationalCharacters G) H p ?_ ?_
    · intro a b
      unfold H
      rw [map_mul, map_mul]
      exact characterLog_mul F G _ _
    · intro χ
      exact (hR.contMDiff_iff_comp_symm (fun y => characterLog F G (ofInfinite F G y) χ)).mp
        (contMDiff_infiniteCharacterLog F G hsmooth χ)
  have hexp : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) :=
    Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  exact hexp.contMDiff.comp hs

end Langlands.TraceFormula.TwistedDiscrete
