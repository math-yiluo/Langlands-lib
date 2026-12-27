import Langlands.GroupScheme.Derived.OpenCentralFactor
import Langlands.Stabilization.TwistedElliptic.WideCentralProductCoverTorus
import Langlands.Stabilization.TwistedElliptic.WideCoverTorus
import Langlands.Stabilization.TwistedElliptic.CriterionTransporter

/-! # Geometric adelic decomposition in a central product -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

/-- Apply connected decomposition in the actual subgroup, using the derived
cover of the open subgroup of the factor. -/
theorem wideCentralProductCoverTorus_of_wideCoverTorus (h : WideCoverTorusStatement.{u}) :
    WideCentralProductCoverTorusStatement.{u} := by
  intro F _ _ K A M E D C T a m e d π t hA ha hm hle he hπ hl hT ht hta hmax y hy
  let P := CentralFactor.ofLocalProduct ha hm hle hl
  have : Mono t.hom.hom := ht.mono_overHom
  have : Mono a.hom.hom := ha.mono_overHom
  obtain ⟨tA, hta'⟩ := SubgroupFunctor.exists_factor_of_range_le hta
  have hmaxA : IsMaximalTorus tA := by
    refine ⟨hT, ha.of_comp (by rw [hta']; exact ht), ?_⟩
    intro T' t' f hT' ht' hf
    exact hmax T' (t' ≫ a) f hT' (ht'.comp ha)
      (SubgroupFunctor.range_le_of_factor t' rfl) (by rw [← Category.assoc, hf, hta'])
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨X, s, hx⟩ := h (d ≫ e ≫ P.inclusion) π tA (P.derivedCover hA he hπ) hmaxA x
  refine ⟨X, s, ?_⟩
  rw [hx, map_mul]
  simp only [← wideMap_comp, Category.assoc, P.comp, hta']

end Langlands.Stabilization.TwistedElliptic
