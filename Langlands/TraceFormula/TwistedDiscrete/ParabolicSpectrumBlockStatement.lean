import Langlands.Global.AdelicSpectralDecompositionStatement
import Langlands.Global.AdelicCanonicalL2Iso
import Langlands.TraceFormula.QuotientCharacterMultiplier
import Langlands.TraceFormula.DivisionAlgebraSimpleTraceComparisonStatement
import Langlands.TraceFormula.TwistedDiscrete.Basic
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

/-! # Parabolic blocks of a twisted convolution operator -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete

open Global Global.AdelicGroupPoints Global.RestrictionSplitCentre GroupScheme ProperLevi

set_option autoImplicit false

/-- Right translation and convolution commute with the projections onto standard
parabolic spectra. Twisted convolution has zero block between the source and any
standard parabolic outside the association class of its transported target. -/
def ParabolicSpectrumBlockStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G N P₀ : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom] [IsAffine P₀.X.left]
    {D : InductionData F G} (p₀ : P₀ ⟶ G) [IsClosedImmersion p₀.hom.hom.left]
    (Y : InducingParabolic D N),
    IsMinimalParabolicSubgroup p₀ → IsIwasawaCompact p₀ D.K →
    SubgroupFunctor.range p₀ ≤ SubgroupFunctor.range Y.p →
    let ρ := canonicalL2RightAction F G centralSplitTorusCharacter D.hG
    let W := parabolicSpectrum Y.hK D.rho D.hsmooth D.hcalc Y.iU Y.l Y.r Y.hA Y.hT
    haveI : CompleteSpace W := Submodule.topologicalClosure.completeSpace _
    (∀ g v, W.starProjection (ρ g v) = ρ g (W.starProjection v)) ∧
    ∀ (f : AdelicGroupPoints F G → ℂ) (hf : Integrable f Measure.haar),
    let R := canonicalIntegratedAction F G D.hG f hf
    W.starProjection ∘L R = R ∘L W.starProjection ∧
    ∀ {M : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
      {D' : InductionData F G} (X : InducingParabolic D' M)
      (τ : G ≅ G) (e : Y.P ≅ X.P) (m : N ≅ M) (u : Y.U ≅ X.U),
    e.hom ≫ X.p = Y.p ≫ τ.inv → Y.l ≫ e.hom = m.hom ≫ X.l →
    Y.iU ≫ e.hom = u.hom ≫ X.iU →
    (∀ g, AdelicGroupPoints.map F G G τ.inv g ∈ D'.K ↔ g ∈ D.K) →
    ∀ (χ : AdelicGroupPoints F G →* Circle) (hχ : Continuous χ)
      (hΓ : ∀ g ∈ canonicalRationalSubgroup F G, χ g = 1),
    haveI := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.hG
    let U := (quotientCharacterMultiplier (canonicalRationalSubgroup F G) χ hΓ
      (canonicalMeasure F G) hχ).trans (canonicalL2Iso (F := F) τ.symm)
    let T := R ∘L U.toContinuousLinearEquiv.toContinuousLinearMap
    let V := parabolicSpectrum X.hK D'.rho D'.hsmooth D'.hcalc X.iU X.l X.r X.hA X.hT
    haveI : CompleteSpace V := Submodule.topologicalClosure.completeSpace _
    TwistCovariant ρ (adelicPointsIso F τ).toMulEquiv χ U ∧
    W.starProjection ∘L T = T ∘L V.starProjection ∧
    ∀ {L : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom] (Z : InducingParabolic D L),
    SubgroupFunctor.range p₀ ≤ SubgroupFunctor.range Z.p →
    let B := parabolicSpectrum Z.hK D.rho D.hsmooth D.hcalc Z.iU Z.l Z.r Z.hA Z.hT
    haveI : CompleteSpace B := Submodule.topologicalClosure.completeSpace _
    let assoc := ∃ (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : L ⟶ N),
      IsWeylConjugation Y.p Y.l Z.p Z.l w c
    (assoc → B.starProjection ∘L T = T ∘L V.starProjection) ∧
    (¬ assoc → B.starProjection ∘L T ∘L V.starProjection = 0)

end Langlands.TraceFormula.TwistedDiscrete
