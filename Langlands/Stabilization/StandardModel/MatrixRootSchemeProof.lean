import Langlands.Stabilization.StandardModel.MatrixDualWeights
import Langlands.Stabilization.StandardModel.MatrixRootSchemeStatement

/-! # Roots in a closed complex matrix representation -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Stabilization.StandardModel

theorem matrixRootScheme : MatrixRootSchemeStatement := by
  intro n H T c G ρ hG hρ hr S i hS _ e X he hX
  have := hG.isAffineHom
  have := hG.smooth
  have : IsClosedImmersion ρ.hom.hom.left := hρ
  have : Mono ρ.hom.hom := Over.mono_of_mono_left _
  have hinj := MatrixDual.injective ρ
  have hrange := MatrixDual.range ρ hG hr
  have hw := MatrixDual.weights i ρ c hS e X he hX
  refine ⟨?_, ρ.kernelDifferential ℂ, hinj, hrange, hw⟩
  intro α
  rw [GroupScheme.mem_roots, Submodule.ne_bot_iff, map_ne_zero_iff X X.injective]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨Y, hY, ht, hwt⟩
    have hy : Y ∈ Set.range (ρ.kernelDifferential ℂ) := hrange.symm ▸ ht
    obtain ⟨v, rfl⟩ := hy
    exact ⟨v, (hw α v).mpr hwt, (map_ne_zero_iff _ hinj).mp hY⟩
  · rintro ⟨v, hv, hne⟩
    refine ⟨ρ.kernelDifferential ℂ v, (map_ne_zero_iff _ hinj).mpr hne, ?_, (hw α v).mp hv⟩
    exact (show ρ.kernelDifferential ℂ v ∈ {Y | Tangent H Y} by
      rw [← hrange]
      exact ⟨v, rfl⟩)

end Langlands.Stabilization.StandardModel
