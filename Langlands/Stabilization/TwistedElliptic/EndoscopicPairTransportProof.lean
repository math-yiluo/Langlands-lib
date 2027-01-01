import Langlands.Stabilization.TwistedElliptic.EndoscopicPairTransport
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusModelProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusGeometricProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusDescentProof
import Langlands.Stabilization.TwistedElliptic.EllipticTorusTransportProof
import Langlands.Stabilization.TwistedElliptic.ToralTransportDescentProof

/-! # Elliptic transport, rationality and stable representatives -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

theorem endoscopicPairTransport : EndoscopicPairTransportStatement.{u} := by
  intro F _ _ L
  refine ⟨endoscopicTorusModel L, endoscopicTorusGeometric L, ?_⟩
  intro G hG θ D X
  constructor
  · intro hell
    obtain ⟨Y,d,hY,⟨x,hx⟩,hu,hv,hi⟩ := ellipticTorusTransport X hell
    obtain ⟨ht,hr,_⟩ := toralTransportDescent D X.point X.special Y x d hx hu
    refine ⟨Y,d,x,hY,hx,hu,hv,ht,hr,?_⟩
    rw [hx]
    exact hi
  · intro Y x hx
    apply endoscopicTorusDescent D Y x
    rw [hx]
    exact X.special

/-- Exactly the additional universal hypothesis in the stable version. -/
theorem endoscopicPair_iff_identification :
    EndoscopicPairStatement.{u} ↔ EllipticTorusIdentificationStatement.{u} := by
  constructor
  · intro ht F _ _ L G hG θ D X
    exact ((ht L).2.2 hG D X).1
  · intro hi F _ _ L
    obtain ⟨hm,hg,ht⟩ := endoscopicPairTransport L
    refine ⟨hm,hg,?_⟩
    intro G hG θ D X
    exact ⟨hi L hG D X, (ht hG D X).2⟩

theorem SpecialData.hasIdentifiedTorus_of_commutative
    {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    {θ : G ≅ G} {D : TwistedInnerForm θ L} (X : SpecialData D) (he : X.Elliptic)
    (hc : ∀ a ∈ L.I X.point, ∀ b ∈ L.I X.point, a * b = b * a) :
    X.HasIdentifiedTorus := by
  obtain ⟨Y,d,x,hY,_,_,_,_,_,hi⟩ := ((endoscopicPairTransport L).2.2 hG D X).1 he
  exact ⟨Y,Y.incl x,d,hY,hi hc,x,rfl⟩

end Langlands.Stabilization.TwistedElliptic
