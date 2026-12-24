import Langlands.Stabilization.Vanishing.LocalComponent

/-! # Continuity of localization on placed fixed centres -/

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.LocalDuality Multiplicative

namespace Langlands.Stabilization.Vanishing

variable {D H : BasedDatum.{0,0,0}} {Γ Δ : Type*} [Group Γ] [Group Δ]
  (i : DualTorusPlacement D H) (s : Γ →* basedAutomorphisms H.datum H.base) (δ : Δ →* Γ)

/-- Localizing leaves the point of the ambient torus unchanged. -/
theorem onTorus_localPoint (z : i.fixedCenter s) : i.onTorus (localPoint i s δ z).val = z.val :=
  congrArg (fun t : i.fixedCenter s => t.val) ((unplace i s).symm_apply_apply z)

theorem localComponent : LocalComponentStatement i s δ := by
  refine ⟨onTorus_localPoint i s δ, ?_⟩
  let S := i.fixedCenter s
  let ev : S →* (D.Y → ℂˣ) :=
    { toFun := fun t y => t.val (ofAdd y)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let _ : TopologicalSpace S := TopologicalSpace.induced ev inferInstance
  let _ : IsTopologicalGroup S := isTopologicalGroup_induced ev
  have hc : Continuous (localPoint i s δ : S → pinnedFixedCentre H (s.comp δ)) := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro y
    obtain ⟨x, rfl⟩ := i.onto y
    have heq (z : S) : pinnedCoordinates H (s.comp δ) (localPoint i s δ z) (i.characters x) =
        ev z x := DFunLike.congr_fun (onTorus_localPoint i s δ z) (ofAdd x)
    change Continuous fun z : S => pinnedCoordinates H (s.comp δ) (localPoint i s δ z)
      (i.characters x)
    simp_rw [heq]
    exact (continuous_apply x).comp (show Continuous ev from continuous_induced_dom)
  have hsub := hc.image_connectedComponent_subset (1 : S)
  rw [map_one] at hsub
  intro z hz
  change z.val ∈ (Subgroup.connectedComponentOfOne S).map S.subtype at hz
  obtain ⟨u, hu, heq⟩ := hz
  have huz : u = z := Subtype.ext heq
  subst u
  have h : pinnedComponent H (s.comp δ) (localPoint i s δ z) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (hsub ⟨z, hu, rfl⟩)
  refine ⟨h, fun χ => ?_⟩
  exact (congrArg χ h).trans (map_one χ)

end Langlands.Stabilization.Vanishing
