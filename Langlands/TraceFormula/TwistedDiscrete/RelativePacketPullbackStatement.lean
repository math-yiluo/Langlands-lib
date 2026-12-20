import Langlands.TraceFormula.TwistedDiscrete.ShiftedSection
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
import Langlands.TraceFormula.QuotientCharacterMultiplier
import Langlands.Global.AdelicCanonicalL2Iso
import Langlands.Global.AdelicEisensteinConstantTermStatement

/-! # Pullback of relative wave packets on the canonical quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete

open Global Global.AdelicGroupPoints Global.RestrictionSplitCentre GroupScheme ProperLevi

set_option autoImplicit false

/-- A comparison of inducing forms and regular cones gives a comparison of
relative wave packets and their closed spans under the canonical unitary. -/
def RelativePacketPullbackStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M N : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom]
    {D D' : InductionData F G} (X : InducingParabolic D M) (Y : InducingParabolic D' N)
    (τ : G ≅ G) (e : Y.P ≅ X.P), e.hom ≫ X.p = Y.p ≫ τ.inv →
    (∀ g ∈ D'.K, AdelicGroupPoints.map F G G τ.inv g ∈ D.K) →
    ∀ (χ : AdelicGroupPoints F G →* Circle) (hχ : Continuous χ)
      (hΓ : ∀ g ∈ canonicalRationalSubgroup F G, χ g = 1)
      (ν : relativeParameterSpace (F := F) Y.p),
    (∀ v, X.IsForm v → Y.IsForm (shiftedSection Y.hK τ χ ν v)) →
    (∀ R : ℝ, ∃ S : ℝ, ∀ lam : ComplexCharacterParameter F X.P,
      Y.r.IsRegularParameter Y.hA Y.hT S
        (parameterRestrict e.hom lam + imaginaryParameter F Y.P ν) →
      X.r.IsRegularParameter X.hA X.hT R lam) →
    haveI := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.hG
    let U := (quotientCharacterMultiplier (canonicalRationalSubgroup F G) χ hΓ
      (canonicalMeasure F G) hχ).trans (canonicalL2Iso (F := F) τ.symm)
    (∀ Θ, IsRelativeWavePacket X.hK D.rho D.hsmooth D.hcalc X.iU X.l X.r X.hA X.hT Θ →
      IsRelativeWavePacket Y.hK D'.rho D'.hsmooth D'.hcalc Y.iU Y.l Y.r Y.hA Y.hT
        (packetPullback τ χ Θ)) ∧
    (∀ Θ, IsRelativeWavePacket X.hK D.rho D.hsmooth D.hcalc X.iU X.l X.r X.hA X.hT Θ →
      ∀ f : Lp ℂ 2 (canonicalMeasure F G),
        ⇑f =ᵐ[canonicalMeasure F G] (fun z => Θ z.out) →
        ⇑(U f) =ᵐ[canonicalMeasure F G] fun z => packetPullback τ χ Θ z.out) ∧
    ∀ f ∈ parabolicSpectrum X.hK D.rho D.hsmooth D.hcalc X.iU X.l X.r X.hA X.hT,
      U f ∈ parabolicSpectrum Y.hK D'.rho D'.hsmooth D'.hcalc Y.iU Y.l Y.r Y.hA Y.hT

end Langlands.TraceFormula.TwistedDiscrete
