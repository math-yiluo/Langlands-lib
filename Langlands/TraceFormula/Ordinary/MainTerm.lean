import Langlands.TraceFormula.Ordinary.IsotypicExpansion
import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace
import Langlands.Global.AdelicNormOneCanonicalTranslate

/-! # The ordinary term for the ambient group -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

local notation "H" => normOneSubgroup F G
local notation "L2" => Lp ℂ 2 (canonicalMeasure F G)
local notation "R" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Γ" => rationalNormOneSubgroup F G

/-- The right regular action on the canonical quotient restricted to the norm-one
group, with the identity intertwiner. -/
def mainTerm : TraceTerm.{0,0} H where
  E := L2
  ρ := (R).comp (H).subtype
  isometry g := norm_canonicalL2RightAction hG g.val
  continuous x := (continuous_canonicalL2RightAction_orbit hG x).comp continuous_subtype_val
  U := LinearIsometryEquiv.refl ℂ _
  commute _ _ := rfl

namespace mainTerm

theorem action (g : H) (x : L2) : (mainTerm hG).ρ g x = R g.val x := rfl

/-- The full action factors through the canonical projection to norm one. -/
theorem action_projection (g : AdelicGroupPoints F G) (x : L2) :
    (mainTerm hG).ρ (canonicalNormOneProjection hG g) x = R g x := by
  apply (canonicalNormOnePullback hG).injective
  rw [action, canonicalNormOnePullback_rightAction, canonicalNormOneProjection_coe,
    canonicalNormOnePullback_rightAction]

/-- Under pullback to the norm-one quotient this is exactly right translation. -/
theorem pullback (g : H) (x : L2) :
    canonicalNormOnePullback hG ((mainTerm hG).ρ g x) =
      normOneL2RightTranslate hG g (canonicalNormOnePullback hG x) := by
  rw [action, canonicalNormOnePullback_rightAction, canonicalNormOneProjection_coe]

theorem central_rational (z : H) (hz : z ∈ Subgroup.center H) (hr : z ∈ Γ)
    (x : (mainTerm hG).E) : (mainTerm hG).ρ z x = x := by
  apply (canonicalNormOnePullback hG).injective
  refine (pullback hG z x).trans ?_
  apply Lp.ext
  refine (normOneL2RightTranslate_ae hG z _).trans ?_
  refine Filter.Eventually.of_forall fun q => congrArg (⇑(canonicalNormOnePullback hG x)) ?_
  change LeftCosetSpace.rightTranslate Γ z q = q
  obtain ⟨g, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
  rw [LeftCosetSpace.rightTranslate_mk, Subgroup.mem_center_iff.mp hz g]
  exact LeftCosetSpace.mk_subgroup_mul Γ ⟨z, hr⟩ g

/-- The main coefficient at an occurring class is its ordinary multiplicity. -/
theorem coefficient (i : (mainTerm hG).Part) :
    (mainTerm hG).coefficient ((mainTerm hG).classOf i) =
      (Module.finrank ℂ (multiplicity (mainTerm hG).isometry ((mainTerm hG).model i).P) : ℂ) := by
  rw [TraceTerm.coefficient_classOf]
  exact ((mainTerm hG).model i).multiplicityTrace_refl

theorem operator_apply (dg : Measure H) [IsFiniteMeasureOnCompacts dg] (f : C_c(H, ℂ)) (x : L2) :
    (mainTerm hG).operator dg f x = ∫ g : H, f g • R g.val x ∂dg := by
  rfl

end mainTerm

end Langlands.TraceFormula.Ordinary
