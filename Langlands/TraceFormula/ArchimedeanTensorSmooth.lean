import Langlands.TraceFormula.BaseChangeGlobalizationTensor
import Langlands.Global.ArchimedeanConvolution
import Langlands.Global.ArchimedeanPlaceSplitting

/-! # Smoothness of tensor tests at the actual infinite completions -/

noncomputable section

universe u

open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Langlands.Global Langlands.Global.ArchimedeanGL
open scoped Classical ContDiff Manifold Matrix.Norms.Operator CompactlySupported

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] {n : ℕ}

local notation "RM" => Matrix (Fin n) (Fin n) ℝ
local notation "CM" => Matrix (Fin n) (Fin n) ℂ

/-- Real smoothness in the completion coordinate at an infinite place. -/
def IsSmoothInfiniteLocalTest (v : NumberField.InfinitePlace F) (b : GL (Fin n) v.Completion → ℂ) : Prop :=
  (∀ hv : v.IsReal, ContMDiff 𝓘(ℝ, RM) 𝓘(ℝ, ℂ) ∞
    (fun x : RMˣ => b (Matrix.GeneralLinearGroup.map (ringEquivRealOfIsReal hv).symm.toRingHom x))) ∧
  (∀ hv : v.IsComplex, ContMDiff 𝓘(ℝ, CM) 𝓘(ℝ, ℂ) ∞
    (fun x : CMˣ => b (Matrix.GeneralLinearGroup.map (ringEquivComplexOfIsComplex hv).symm.toRingHom x)))

private theorem infiniteAdelicGLCoordinates_symm_real [NumberField F]
    (v : NumberField.InfinitePlace F) (hv : v.IsReal) (x : ArchimedeanGL F n) :
    infiniteAdelicGLCoordinates F n ((archimedeanGLCoordinates F n).symm x) v =
      Matrix.GeneralLinearGroup.map (ringEquivRealOfIsReal hv).symm.toRingHom
        (realPlaceGLProjection ⟨v, hv⟩ x) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact infiniteAdeleCoordinates_symm_real F (x.val i j) v hv

private theorem infiniteAdelicGLCoordinates_symm_complex [NumberField F]
    (v : NumberField.InfinitePlace F) (hv : v.IsComplex) (x : ArchimedeanGL F n) :
    infiniteAdelicGLCoordinates F n ((archimedeanGLCoordinates F n).symm x) v =
      Matrix.GeneralLinearGroup.map (ringEquivComplexOfIsComplex hv).symm.toRingHom
        (complexPlaceGLProjection ⟨v, hv⟩ x) := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  exact infiniteAdeleCoordinates_symm_complex F (x.val i j) v hv

/-- A compact tensor of smooth local tests is a compact smooth archimedean kernel. -/
def archimedeanSmoothTensor [NumberField F]
    (b : ∀ v : NumberField.InfinitePlace F, C_c(GL (Fin n) v.Completion, ℂ))
    (hb : ∀ v, IsSmoothInfiniteLocalTest v (b v)) : SmoothCompactKernel F n := by
  let f := archimedeanTensorTest F n b
  refine ⟨⟨f, ?_⟩, f.hasCompactSupport⟩
  change ContMDiff 𝓘(ℝ, ArchimedeanMatrix F n) 𝓘(ℝ, ℂ) ∞ (fun x : ArchimedeanGL F n =>
    ∏ v, b v (infiniteAdelicGLCoordinates F n ((archimedeanGLCoordinates F n).symm x) v))
  let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact contDiff_mul⟩
  apply contMDiff_finsetProd
  intro v _
  by_cases hv : v.IsReal
  · simp only [infiniteAdelicGLCoordinates_symm_real v hv]
    exact ((hb v).1 hv).comp (contMDiff_realPlaceGLProjection ⟨v, hv⟩)
  · have hc := not_isReal_iff_isComplex.mp hv
    simp only [infiniteAdelicGLCoordinates_symm_complex v hc]
    exact ((hb v).2 hc).comp (contMDiff_complexPlaceGLProjection ⟨v, hc⟩)

/-- The given compact tensor belongs to the compact smooth kernel space if all of
its factors are smooth in their real or complex completion charts. -/
def ArchimedeanTensorSmoothStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (n : ℕ)
    (b : ∀ v : NumberField.InfinitePlace F, C_c(GL (Fin n) v.Completion, ℂ)),
    (∀ v, IsSmoothInfiniteLocalTest v (b v)) →
    ∃ κ : SmoothCompactKernel F n, ∀ x, κ.val.val x = archimedeanTensorTest F n b x

theorem archimedeanTensorSmooth : ArchimedeanTensorSmoothStatement.{u} := by
  intro F _ _ n b hb
  exact ⟨archimedeanSmoothTensor b hb, fun _ => rfl⟩

end Langlands.TraceFormula
