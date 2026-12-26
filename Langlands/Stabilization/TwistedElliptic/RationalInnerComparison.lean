import Langlands.Stabilization.TwistedElliptic.InnerComparison
import Langlands.Stabilization.TwistedElliptic.InnerFormTransport
import Langlands.Stabilization.TwistedElliptic.RationalTransportSteps

/-! # Specialization of inner comparison to rational prenorms -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer InnerFormTransport

universe u

/-- The translated group isomorphism compares the two pairs with inner
Galois discrepancy. -/
theorem RationalPrenormData.translatedComparison {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {hG : IsConnectedReductive G} {θ : G ≅ G}
    {L : QuasiSplitChart F} {D : TwistedInnerForm θ L} {q : Geom L.group}
    {p : rationalPoints G} {w : Geom L.group} (h : RationalPrenormData hG D q p w) :
    InnerComparison (stableι hG θ p) q
      (D.groupIso ≪≫ (overClosure L.group).innerIso ((geomEquiv L.group).symm w)) := by
  obtain ⟨_, ⟨A, rfl, hspec, ha⟩, _, hinner⟩ := h
  let e := D.groupIso ≪≫ (overClosure L.group).innerIso ((geomEquiv L.group).symm w)
  have he (g : Geom G) : geomIso e g = w * geomIso D.groupIso g * w⁻¹ := by
    unfold e
    rw [geomIso_trans, geomIso_innerIso]
  refine ⟨hspec.1, hinner.1, ⟨D.translatedCochain w, ha.symm ▸ A.continuous, ?_⟩, hinner.2⟩
  intro σ g
  rw [he, he, D.group_descent, smul_mul', smul_mul', smul_inv', TwistedInnerForm.translatedCochain]
  group

theorem RationalPrenormData.innerComparison {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {hG : IsConnectedReductive G} {θ : G ≅ G}
    {L : QuasiSplitChart F} {D : TwistedInnerForm θ L} {q : Geom L.group}
    {p : rationalPoints G} {w : Geom L.group} (h : RationalPrenormData hG D q p w) :
    ∃ e : overClosure G ≅ overClosure L.group,
      InnerComparison (stableι hG θ p) q e ∧
        ⇑(geomIso e) = fun g => w * geomIso D.groupIso g * w⁻¹ := by
  refine ⟨_, h.translatedComparison, ?_⟩
  funext g
  rw [geomIso_trans, geomIso_innerIso]

theorem rationalAlignment_of_inner (h : InnerAlignmentStatement.{u}) :
    RationalAlignmentStatement.{u} := by
  intro F _ _ G hG θ L D q M p w hd T R
  obtain ⟨e, hi, he⟩ := hd.innerComparison
  rw [← he]
  exact h hG M e hi T R

theorem rationalCorrection_of_inner (h : InnerCorrectionStatement.{u}) :
    RationalCorrectionStatement.{u} := by
  intro F _ _ G hG θ L D q M p w hd T R
  obtain ⟨e, hi, he⟩ := hd.innerComparison
  rw [← he]
  exact h hG M e hi T R

theorem rationalHomotopy_of_inner (h : InnerHomotopyStatement.{u}) :
    RationalHomotopyStatement.{u} := by
  intro F _ _ G hG θ L D q M p w hd T R
  obtain ⟨e, hi, he⟩ := hd.innerComparison
  rw [← he]
  exact h hG M e hi T R

theorem rationalContinuity_of_inner (h : InnerContinuityStatement.{u}) :
    RationalContinuityStatement.{u} := by
  intro F _ _ G hG θ L D q M p w hd T R
  obtain ⟨e, hi, he⟩ := hd.innerComparison
  rw [← he]
  exact h hG M e hi T R

end Langlands.Stabilization.TwistedElliptic
