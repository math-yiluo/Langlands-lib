import Langlands.TraceFormula.TwistedDiscrete.ShiftedSection
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
import Langlands.TraceFormula.QuotientCharacterMultiplier
import Langlands.Global.AdelicCanonicalL2Iso
import Langlands.Global.AdelicEisensteinConstantTermStatement

/-! # Automorphisms and characters on parabolic spectra -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete

open Global Global.AdelicGroupPoints Global.RestrictionSplitCentre GroupScheme ProperLevi

set_option autoImplicit false

/-- Cofinality of regularity cones for arbitrary presentations, transport of
relative packets and equivalence of the parabolic spectra with their twisted
right actions. The character is evaluated before pullback. -/
def ParabolicSpectrumPullbackStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M N : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom]
    {D D' : InductionData F G} (X : InducingParabolic D M) (Y : InducingParabolic D' N)
    (τ : G ≅ G) (e : Y.P ≅ X.P) (m : N ≅ M),
    e.hom ≫ X.p = Y.p ≫ τ.inv → Y.l ≫ e.hom = m.hom ≫ X.l →
    (∀ R : ℝ, ∃ S : ℝ, ∀ (lam : ComplexCharacterParameter F X.P)
      (ν : RealCharacterParameter F Y.P),
      Y.r.IsRegularParameter Y.hA Y.hT S
        (parameterRestrict e.hom lam + imaginaryParameter F Y.P ν) →
      X.r.IsRegularParameter X.hA X.hT R lam) ∧
    ∀ u : Y.U ≅ X.U, Y.iU ≫ e.hom = u.hom ≫ X.iU →
    (∀ g, AdelicGroupPoints.map F G G τ.inv g ∈ D.K ↔ g ∈ D'.K) →
    ∀ (χ : AdelicGroupPoints F G →* Circle) (hχ : Continuous χ)
      (hΓ : ∀ g ∈ canonicalRationalSubgroup F G, χ g = 1),
    haveI := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.hG
    let U := (quotientCharacterMultiplier (canonicalRationalSubgroup F G) χ hΓ
      (canonicalMeasure F G) hχ).trans (canonicalL2Iso (F := F) τ.symm)
    let ρ := canonicalL2RightAction F G centralSplitTorusCharacter D.hG
    (∀ Θ, IsRelativeWavePacket X.hK D.rho D.hsmooth D.hcalc X.iU X.l X.r X.hA X.hT Θ ↔
      IsRelativeWavePacket Y.hK D'.rho D'.hsmooth D'.hcalc Y.iU Y.l Y.r Y.hA Y.hT
        (packetPullback τ χ Θ)) ∧
    (∀ f, f ∈ parabolicSpectrum X.hK D.rho D.hsmooth D.hcalc X.iU X.l X.r X.hA X.hT ↔
      U f ∈ parabolicSpectrum Y.hK D'.rho D'.hsmooth D'.hcalc Y.iU Y.l Y.r Y.hA Y.hT) ∧
    ∀ g f, ρ g (U f) = (χ (AdelicGroupPoints.map F G G τ.inv g) : ℂ) •
      U (ρ (AdelicGroupPoints.map F G G τ.inv g) f)

end Langlands.TraceFormula.TwistedDiscrete
