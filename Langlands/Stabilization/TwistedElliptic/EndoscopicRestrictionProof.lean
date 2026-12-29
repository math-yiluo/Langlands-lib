import Langlands.Stabilization.TwistedElliptic.EndoscopicRestrictionReduction
import Langlands.Stabilization.TwistedElliptic.SpecialTorusProof
import Langlands.Stabilization.TwistedElliptic.ResolutionVolumeProof
import Langlands.Stabilization.TwistedElliptic.SpecialBracketReductionProof
import Langlands.Stabilization.TwistedElliptic.InnerLawsProof
import Langlands.Stabilization.TwistedElliptic.PreFactorProof
import Langlands.Stabilization.TwistedElliptic.AlignmentReduction
import Langlands.Stabilization.TwistedElliptic.FixedTorusGenerationProof
import Langlands.Stabilization.TwistedElliptic.PreCharacterProof
import Langlands.Stabilization.TwistedElliptic.GeometricCharacterProof

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

universe u

set_option maxHeartbeats 1400000 in
theorem endoscopicRestriction : EndoscopicRestrictionStatement.{u} := by
  intro F _ _ L G hG θ D X hX
  refine ⟨fun T hT hq => ⟨?_, fun a => ?_⟩, fun A a χ hχ => ?_⟩
  · obtain ⟨R, ⟨e⟩⟩ := SpecialData.resolutionAlignment_of_generation fixedTorusGeneration X T hq
    obtain ⟨P, dx, hdx⟩ := resolutionVolume D X.dx X.normalized X.model R
    exact ⟨⟨X.point, X.special, X.model, R, P, dx, hdx⟩, rfl,
      ⟨⟨hq, e.cover, e.overGroup, e.torus, e.overTorus, e.sc, e.overSc, e.square,
        e.quotient, e.overQuotient⟩⟩⟩
  · obtain ⟨hS, -⟩ := specialTorus hG D X hX T hT a
    refine ⟨a.continuous_toSpecial, a.surjective_toSpecial adelicCoefficient.{u}
      (preCharacter X.R.Ssc X.R.maxSsc.1 hS).1, ?_⟩
    have H := innerLaws hG D X.R X.special
    refine ⟨fun g => ?_, fun g z t hz ht => ?_⟩
    · obtain ⟨z, hx⟩ := TorusResolution.exists_hasInnerAb H g
      exact ⟨_, TorusResolution.InnerAb.map a.cover.inv
        (by rw [← a.overGroup, Iso.inv_hom_id_assoc]) a.torus.inv
        (by rw [← a.overTorus, Iso.inv_hom_id_assoc]) a.sc.inv
        (iso_inv_square' a.sc a.cover a.overSc.symm).symm (iso_inv_square' a.sc a.torus a.square)
        ((TorusResolution.innerAb_iff_hasInnerAb X.R D g z).mpr hx)⟩
    · rw [a.toSpecial_ambientToClasses]
      exact congrArg X.R.ambientToClasses (TorusResolution.hasInnerAb_unique H
        (TorusResolution.InnerAb.map (R₁ := T.R) a.cover.hom a.overGroup
          a.torus.hom a.overTorus a.sc.hom a.overSc a.square hz) ht)
  · obtain ⟨hS, g, hg⟩ := specialTorus hG D X hX A.E.torus A.D.elliptic a
    exact EndoscopicTorus.Alignment.lift_of_factor geometricCharacter preCharacter A a hχ hS hg
      (preFactor hG D X hX A.E.torus A.D.elliptic a g hg)

end Langlands.Stabilization.TwistedElliptic
