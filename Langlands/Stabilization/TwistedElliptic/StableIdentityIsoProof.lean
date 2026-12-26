import Langlands.Stabilization.TwistedElliptic.StableIdentityIsoStatement
import Langlands.Stabilization.TwistedElliptic.TorusResolutionSteps
import Langlands.Stabilization.TwistedElliptic.NeutralReductiveStatement
import Langlands.Stabilization.TwistedElliptic.StableCentralizerProof
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer

universe u

/-- The stable centralizer and full centralizer have the same identity component in `G`. -/
theorem Centralizer.exists_stableIdentityIso : StableIdentityIsoStatement.{u} := by
  intro F _ _ G hG θ p
  have : IsClosedImmersion (stableι hG θ p).hom.hom.left := (stableCentralizer hG θ p).1
  have hi : (SubgroupFunctor.range (stableι hG θ p)).IsRepresentedBy (stableι hG θ p) :=
    ⟨Over.mono_of_mono_left _, rfl⟩
  let a := IdentityComponent.map (AffineHomImage.inclusion (multiplication hG θ p))
  have ha : a ≫ identityComponentι (full hG θ p).group ≫ (full hG θ p).hom =
      identityComponentι (stable hG θ p) ≫ stableι hG θ p := by
    rw [← Category.assoc, IdentityComponent.map_identityComponentι, Category.assoc]
    rfl
  let j := hi.liftOfLE _ (neutral_le_stable hG θ p)
  let b := IdentityComponent.factor (stable hG θ p) j
  have hb : b ≫ identityComponentι (stable hG θ p) ≫ stableι hG θ p =
      identityComponentι (full hG θ p).group ≫ (full hG θ p).hom := by
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι]
    exact SubgroupFunctor.IsRepresentedBy.liftOfLE_comp _ _ _
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · apply (cancel_mono (identityComponentι (stable hG θ p))).mp
    apply hi.hom_ext
    simp only [Category.assoc, Category.id_comp, ha, hb]
  · apply (cancel_mono (identityComponentι (full hG θ p).group)).mp
    apply (full hG θ p).represents.hom_ext
    simp only [Category.assoc, Category.id_comp, ha, hb]

/-- Reductivity of the full neutral centralizer suffices for the stable one. -/
theorem stableIdentityReductive_of_neutral (h : NeutralReductiveStatement.{u}) :
    StableIdentityReductiveStatement.{u} := by
  intro F _ _ G hG θ p hqs
  obtain ⟨e, _⟩ := exists_stableIdentityIso hG θ p
  exact IsConnectedReductive.of_iso e (h hG θ p hqs)

end Langlands.Stabilization.TwistedElliptic
