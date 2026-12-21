import Langlands.Endoscopy.Weighted.DescentCorootAnnihilatorsProof

/-! # Restricting a local component character to a globally fixed centre -/

noncomputable section

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.LocalDuality Langlands.Ngo

namespace Langlands.Stabilization.Vanishing

variable {D H : BasedDatum.{0,0,0}} {Γ Δ : Type*} [Group Γ] [Group Δ]
  (i : DualTorusPlacement D H) (s : Γ →* basedAutomorphisms H.datum H.base) (δ : Δ →* Γ)

/-- Express the placed fixed centre in the pinned coordinates of its own group. -/
def unplace : i.fixedCenter s ≃* pinnedFixedCentre H s :=
  ((pinnedFixedCentre H s).equivMapOfInjective i.onTorus
    (DescentCorootData.dualProjection_injective i.onto)).symm

/-- A globally fixed point is fixed for the restricted action. -/
def localPoint : i.fixedCenter s →* pinnedFixedCentre H (s.comp δ) where
  toFun z := ⟨(unplace i s z).val, (unplace i s z).property.1,
    fun σ => (unplace i s z).property.2 (δ σ)⟩
  map_one' := Subtype.ext (congrArg (fun t : pinnedFixedCentre H s => t.val)
    (map_one (unplace i s)))
  map_mul' x y := Subtype.ext (congrArg (fun t : pinnedFixedCentre H s => t.val)
    (map_mul (unplace i s) x y))

/-- Restrict a character of the local component group to the full placed global fixed centre. -/
def restrictLocalCharacter (χ : PinnedComponents H (s.comp δ) →* ℂˣ) :
    i.fixedCenter s →* ℂˣ :=
  χ.comp ((pinnedComponent H (s.comp δ)).comp (localPoint i s δ))

/-- Localization preserves ambient coordinates and kills the neutral component on
passing to local components, as used for the characters in Arthur, §9. -/
def LocalComponentStatement {D H : BasedDatum.{0,0,0}} {Γ Δ : Type*} [Group Γ] [Group Δ]
    (i : DualTorusPlacement D H) (s : Γ →* basedAutomorphisms H.datum H.base) (δ : Δ →* Γ) : Prop :=
  (∀ z : i.fixedCenter s, i.onTorus (localPoint i s δ z).val = z.val) ∧
  ∀ z : i.fixedCenter s, z.val ∈ dualNeutral D (i.fixedCenter s) →
    pinnedComponent H (s.comp δ) (localPoint i s δ z) = 1 ∧
    ∀ χ : PinnedComponents H (s.comp δ) →* ℂˣ, restrictLocalCharacter i s δ χ z = 1

end Langlands.Stabilization.Vanishing
