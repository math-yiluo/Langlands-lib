import Langlands.Stabilization.TwistedElliptic.CentralAnnihilator
import Langlands.Stabilization.TwistedElliptic.DegreeOneDual

/-! # The image of the central projection on components -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.RelativeCentre

open Coefficient Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic
open Endoscopy.LocalDuality CentralDifference CharacterImage Multiplicative

universe u

set_option autoImplicit false
set_option maxHeartbeats 900000

attribute [local instance] connectedComponent_normal

variable {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
  (A : GlobalData F D)

/-- The map of torsion coinvariants from the ambient centre to the
relative centre, in multiplicative notation. -/
abbrev onTorsion := torsionMap (difference A)

private theorem map_component {U V : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] (e : U ≃ₜ* V) :
    (Subgroup.connectedComponentOfOne U).map e.toMulEquiv.toMonoidHom =
      Subgroup.connectedComponentOfOne V := by
  have hf := (show Continuous e from e.continuous).mapsTo_connectedComponent 1
  have hb := (show Continuous e.symm from e.symm.continuous).mapsTo_connectedComponent 1
  rw [map_one] at hf hb
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hf hx
  · intro y hy
    exact ⟨e.symm y, hb hy, e.apply_symm_apply y⟩

private theorem commutes (e : fixedG L ≃ₜ* fixedDual A.G.ρ)
    (he : ∀ z, (A.G.eval.symm (e z).val).val = z.val)
    (hL : L.toMatrixLGroup.IsReductiveModel) (hT : HasDiagonalCartan D.dual)
    (z : centralLifts D) :
    e (onQuotient D (QuotientGroup.mk z)) =
      fixedDualPullback (difference A) (onLifts A hL hT z) := by
  let t : center L.toMatrixLGroup := ⟨z.val, z.property.1⟩
  obtain ⟨y, hy, h⟩ := twist_eval A t
  have hv : A.G.eval.symm (e (onQuotient D (QuotientGroup.mk z))).val = y * t⁻¹ := by
    apply Subtype.ext
    rw [he, onQuotient_mk, Subgroup.coe_mul, Subgroup.coe_inv, hy]
  apply Subtype.ext
  rw [A.G.eval.symm_apply_eq.mp hv, map_mul, map_inv]
  apply MonoidHom.ext
  intro m
  change A.G.eval y (ofAdd m.toAdd) * (A.G.eval t (ofAdd m.toAdd))⁻¹ =
    A.G.eval t (ofAdd (difference A m.toAdd).val)
  rw [h, difference_val, ofAdd_sub, map_div, div_eq_mul_inv]

variable (hL : L.toMatrixLGroup.IsReductiveModel) (hT : HasDiagonalCartan D.dual)

include hL hT in
/-- Evaluation on the torsion coinvariants intertwines projection from a
central lift with pullback along `onTorsion`. -/
theorem component_coordinates :
    ∃ e : CentralComponents (fixedG L) ≃ (Multiplicative (TorsionCoinvariants A.G.ρ) →* ℂˣ),
      ∀ z : centralLifts D, e (projection D (liftClass D (Additive.ofMul z))) =
        (torsionRestriction (relative A).toRepresentation (onLifts A hL hT z)).comp
          (onTorsion A) := by
  obtain ⟨e, he⟩ := (fixedCoordinates A).1
  obtain ⟨_, _, d, hd⟩ := componentDuality A.G.ρ
  let q := QuotientGroup.congr _ _ e.toMulEquiv (map_component e)
  refine ⟨(Additive.toMul.trans q.toEquiv).trans d.toEquiv, fun z => ?_⟩
  change d (component A.G.ρ (e (onQuotient D (QuotientGroup.mk z)))) = _
  rw [hd, commutes A e he hL hT]
  exact MonoidHom.ext (torsionRestriction_fixedDualPullback (difference A) _)

/-- The projection image is the character group of the image on torsion
coinvariants. Only the ambient fixed-centre coordinates need to be
topological for this identification. -/
def projectionDual (hL : L.toMatrixLGroup.IsReductiveModel) (hT : HasDiagonalCartan D.dual) :
    (projection D).range ≃ ((onTorsion A).range →* ℂˣ) := by
  let e := (component_coordinates A hL hT).choose
  have he := (component_coordinates A hL hT).choose_spec
  have hi (x : CentralComponents (fixedG L)) :
      x ∈ (projection D).range ↔ e x ∈ pullbacks (onTorsion A) := by
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨z, rfl⟩ := liftClass_surjective D c
      exact ⟨torsionRestriction (relative A).toRepresentation (onLifts A hL hT z.toMul),
        (he z.toMul).symm⟩
    · rintro ⟨χ, hχ⟩
      let : Module.Finite ℤ (relative A).toSubmodule := inferInstance
      obtain ⟨ψ, hψ⟩ := torsionRestriction_surjective (relative A).toRepresentation χ
      obtain ⟨z, rfl⟩ := onLifts_surjective A hL hT ψ
      refine ⟨liftClass D (Additive.ofMul z), e.injective ?_⟩
      rw [show e _ = _ from he z, hψ]
      exact hχ
  exact (e.subtypeEquiv hi).trans (dual (onTorsion A)).symm.toEquiv

/-- Order comparison with the integral image, using finite abelian self-duality. -/
def projectionImage (hL : L.toMatrixLGroup.IsReductiveModel) (hT : HasDiagonalCartan D.dual) :
    (projection D).range ≃ (onTorsion A).range := by
  let : Finite (TorsionCoinvariants A.G.ρ) := (componentDuality A.G.ρ).1
  let : Finite (onTorsion A).range := Finite.of_surjective _ (onTorsion A).rangeRestrict_surjective
  exact (projectionDual A hL hT).trans
    (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (onTorsion A).range ℂ).some.toEquiv

end Langlands.Stabilization.TwistedElliptic.RelativeCentre
