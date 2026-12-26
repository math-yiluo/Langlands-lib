import Langlands.Stabilization.TwistedElliptic.ProjectionIndex
import Langlands.Stabilization.TwistedElliptic.StableCentralizer
import Langlands.GroupScheme.Reductive.DominantMultipleCoefficients
import Langlands.Stabilization.TwistedElliptic.StableRestriction

/-! # Restriction of characters to a stable twisted centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open Coefficient GroupScheme Endoscopy.SimultaneousTransfer Representation

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (θ : G ≅ G)

/-- Pullback of rational characters along the automorphism in the twisted chart. -/
def twistOnCharacters : rationalCharacters G ≃ₗ[ℤ] rationalCharacters G :=
  characterTwist θ

theorem twistOnCharacters_apply (χ : rationalCharacters G) :
    twistOnCharacters θ χ = characterRestrict θ.hom χ := rfl

namespace Centralizer

variable [CharZero F] (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)

/-- Character restriction from the full coinvariants, including their torsion. -/
def restrictCoinvariants :
    Coinvariants (twistPowers (twistOnCharacters θ)) →+ rationalCharacters (stable hG θ p) :=
  restriction hG θ p

theorem restrictCoinvariants_mk (χ : rationalCharacters G) :
    restrictCoinvariants hG θ p (Coinvariants.mk (twistPowers (twistOnCharacters θ)) χ) =
      characterRestrict (stableι hG θ p) χ := rfl

theorem restrictCoinvariants_range :
    (restrictCoinvariants hG θ p).range = (characterRestrict (stableι hG θ p)).range :=
  restriction_range hG θ p

theorem restrictCoinvariants_invariantProjection
    (χ : LinearMap.ker ((twistOnCharacters θ).toLinearMap - 1)) :
    restrictCoinvariants hG θ p (invariantProjection (twistOnCharacters θ) χ) =
      characterRestrict (stableι hG θ p) χ.val := rfl

/-- The kernel after descent is the ordinary kernel of restriction
modulo the twist differences. -/
def restrictCoinvariantsKerEquiv :
    let K := (characterRestrict (stableι hG θ p)).ker
    let d := ((twistOnCharacters θ).toLinearMap - 1).toAddMonoidHom
    (K ⧸ d.range.comap K.subtype) ≃+ (restrictCoinvariants hG θ p).ker := by
  intro K d
  let q := (Coinvariants.mk (twistPowers (twistOnCharacters θ))).toAddMonoidHom
  let f : K →+ (restrictCoinvariants hG θ p).ker :=
    (q.comp K.subtype).codRestrict _ (fun χ => χ.property)
  have hs : Function.Surjective f := by
    rintro ⟨z, hz⟩
    obtain ⟨χ, rfl⟩ := Coinvariants.mk_surjective _ z
    exact ⟨⟨χ, hz⟩, rfl⟩
  have hk : d.range.comap K.subtype = f.ker := by
    ext χ
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    change χ.val ∈ d.range ↔ Coinvariants.mk (twistPowers (twistOnCharacters θ)) χ.val = 0
    rw [Coinvariants.mk_eq_zero, twistPowers_ker]
    rfl
  exact (QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hs)

end Centralizer

end Langlands.Stabilization.TwistedElliptic
