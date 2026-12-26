import Langlands.Stabilization.TwistedElliptic.AdelicCoefficientProof
import Langlands.Stabilization.TwistedElliptic.SpecialSpaceInputs
import Langlands.Stabilization.TwistedElliptic.TransporterInputs

/-! # Galois continuity on the enlargement and the two covering groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic AdelicCoefficient

universe u

/-- A geometric adelic point of a connected reductive group has a locally constant
Galois orbit map. -/
theorem isLocallyConstant_widePoints {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (x : WidePoints G) : IsLocallyConstant fun σ : Gal F => action G σ x := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨H, hH, hx⟩ := exists_open_fix G x
  exact isLocallyConstant_orbit (action G) x hH H.one_mem hx

/-- Galois continuity on the enlarged group, the connected stable group and its torus. -/
theorem enlargementWideContinuity : EnlargementWideContinuityStatement.{u} := by
  intro F _ _ L q M R P
  exact ⟨isLocallyConstant_widePoints P.reductive, isLocallyConstant_widePoints P.connected,
    isLocallyConstant_points P.S P.torusS⟩

/-- Galois continuity on the simply connected covers of the derived groups. -/
theorem coverGaloisContinuity : CoverGaloisContinuityStatement.{u} := by
  intro F _ _ L q M R
  exact ⟨isLocallyConstant_widePoints
    R.coverI.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive,
    isLocallyConstant_widePoints
    R.coverG.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive⟩

end Langlands.Stabilization.TwistedElliptic
