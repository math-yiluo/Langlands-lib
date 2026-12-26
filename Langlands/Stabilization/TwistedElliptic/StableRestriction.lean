import Langlands.GroupScheme.Reductive.DominantMultipleCoefficients
import Langlands.Stabilization.Coefficient.KappaProof
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof

/-! # Restriction of rational characters to the stable centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer Coefficient Representation

universe u

set_option autoImplicit false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Pullback of ambient rational characters under the twist. -/
def characterTwist (θ : G ≅ G) : rationalCharacters G ≃ₗ[ℤ] rationalCharacters G where
  toFun := characterRestrict θ.hom
  invFun := characterRestrict θ.inv
  left_inv χ := by
    change (characterRestrict θ.inv).comp (characterRestrict θ.hom) χ = χ
    rw [← characterRestrict_comp, θ.inv_hom_id, characterRestrict_id]; rfl
  right_inv χ := by
    change (characterRestrict θ.hom).comp (characterRestrict θ.inv) χ = χ
    rw [← characterRestrict_comp, θ.hom_inv_id, characterRestrict_id]; rfl
  map_add' := map_add (characterRestrict θ.hom)
  map_smul' := (characterRestrict θ.hom).toIntLinearMap.map_smul

namespace Centralizer

variable [CharZero F] (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)

theorem stableι_adjoint : stableι hG θ p ≫ (adjointAt θ p).hom = stableι hG θ p := by
  apply hom_ext_points
  intro U x
  rw [Grp.comp_hom_hom, ← Category.assoc]
  exact (mem_endomorphismFixedSubgroup _ _).mp
    (stable_le_full hG θ p U (SubgroupFunctor.mem_range.mpr ⟨x, rfl⟩))

theorem restrict_twist (χ : rationalCharacters G) :
    characterRestrict (stableι hG θ p) (characterTwist θ χ) =
      characterRestrict (stableι hG θ p) χ := by
  apply Additive.toMul.injective
  change stableι hG θ p ≫ θ.hom ≫ χ.toMul = stableι hG θ p ≫ χ.toMul
  calc
    _ = stableι hG θ p ≫ (adjointAt θ p).hom ≫ χ.toMul := by
      rw [adjointAt, Iso.trans_hom, Category.assoc, DominantMultiple.innerIso_hom_comp_character]
    _ = _ := by rw [← Category.assoc, stableι_adjoint]

/-- Restriction to the entire stable centralizer factors through the twist
coinvariants, before dividing by torsion on either side. -/
def restriction : Coinvariants (twistPowers (characterTwist θ)) →+
    rationalCharacters (stable hG θ p) :=
  ((Coinvariants.ker (twistPowers (characterTwist θ))).liftQ
    (characterRestrict (stableι hG θ p)).toIntLinearMap (by
      rw [twistPowers_ker]
      rintro _ ⟨χ,rfl⟩
      change characterRestrict (stableι hG θ p) (characterTwist θ χ - χ) = 0
      rw [map_sub, restrict_twist, sub_self])).toAddMonoidHom

theorem restriction_mk (χ : rationalCharacters G) :
    restriction hG θ p (Coinvariants.mk (twistPowers (characterTwist θ)) χ) =
      characterRestrict (stableι hG θ p) χ := rfl

theorem restriction_range : (restriction hG θ p).range =
    (characterRestrict (stableι hG θ p)).range := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨χ,rfl⟩ := Coinvariants.mk_surjective _ y
    exact ⟨χ,rfl⟩
  · rintro ⟨χ,rfl⟩
    exact ⟨Coinvariants.mk (twistPowers (characterTwist θ)) χ,rfl⟩

end Centralizer

end Langlands.Stabilization.TwistedElliptic
