import Langlands.TraceFormula.Ordinary.CentralTorusAverage
import Langlands.TraceFormula.Ordinary.RationalGLTwoProjection

/-! # Rational GL₂ with an algebraic central torus -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary.RationalGLTwo

open CentralFibre TwistedDiscrete TwistedDiscrete.ProperLevi CentralTorus

variable {n : ℕ} (e : RealCharacterDual ℚ GLTwo.G ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (frame : ArchCartanFrame ℚ GLTwo.G pair.D.hsmooth)
    {T : GroupScheme (Spec (CommRingCat.of ℚ))}
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom]
    (j : T ⟶ GLTwo.G) [IsClosedImmersion j.hom.hom.left] (hT : IsTorus T) (hj : IsCentral j)
    (ζ : AdelicGroupPoints ℚ T →* Circle) (hζ : Continuous ζ)
    (ha : ∀ q, ζ (rational ℚ T q) = 1) (dz : Measure (normOneSubgroup ℚ T)) [dz.IsHaarMeasure]
    (t : ℝ)

local notation "D₀" => MeasuredGLTwo.standardCompacts
local notation "A₀" => CentralTorus.datum j hT hj D₀ ζ hζ dz
local notation "ha₀" => CentralTorus.automorphic j hT hj D₀ ζ hζ dz ha
local notation "Q₀" => LeftQuotient (CentralDatum.principal A₀)
local notation "Q₁" => LeftQuotient (kernel (CentralDatum.Z A₀))
local notation "v" => kernelEquiv j hT hj
local notation "dq" => CentralDatum.principalProbability A₀
local notation "dn" => ordinaryDatum.fibreHaar pair.D.hG e
local notation "P" => exchange e frame
local notation "S" => DiscreteData.atRadius (data e frame) t

local instance principalMeasurable : MeasurableSpace Q₀ := borel _
local instance principalBorel : BorelSpace Q₀ := ⟨rfl⟩
local instance ambientMeasurable : MeasurableSpace Q₁ := borel _
local instance ambientBorel : BorelSpace Q₁ := ⟨rfl⟩

variable (B : (CentralTorus.datum j hT hj MeasuredGLTwo.standardCompacts ζ hζ dz).Level)

/-- The weighted proper term on a level of a central torus datum with
the standard compacts. Both quotient measures are determined internally. -/
def torusAt : B.space →ₗ[ℂ] ℂ := properAt e frame A₀ t B ha₀ rfl

local notation "Y" => torusAt e frame j hT hj ζ hζ ha dz t B
local notation "C₀" => component e frame A₀ ha₀

include ha in
private theorem trivial :
    ∀ r : (A₀).principal, ∀ x, (P).ρ r.val.val x = x :=
  (C₀).trivialOn (some (index e frame))

variable (g : MeasuredGLTwo.standardCompacts.normOne)

local notation "J" => fun z : kernel (CentralDatum.Z A₀) =>
  TraceTerm.trace P S dn (CentralLift.translate z (Subtype.val g))

include ha in
theorem torus_integrable :
    Integrable (fun q : NormOneRationalQuotient ℚ T => (J) (v q.out) * (ζ q.out.val : ℂ))
      (probability ℚ T) := by
  have hi : Integrable (fun q : Q₀ => (J) q.out * ((A₀).onKernel q.out : ℂ)) dq :=
    MeasuredGLTwo.exchange_integrable glTwoFamily e leviHeightAction glTwoCoefficient frame
      A₀ ha₀ dq (A₀).principalProbability_right ((A₀).ambientQuotient pair.D.hG e)
      ((A₀).ambientQuotient_compatible pair.D.hG e) rfl t g
  let d := descend (A₀).principal J
    ((P).trace_principal S dn g.val (A₀).principal (A₀).central_kernel
      (trivial e frame j hT hj ζ hζ ha dz))
  have he (z : kernel (A₀).Z) : (J) (leftQuotientMap (A₀).principal z).out = (J) z := by
    change d (Quotient.mk _ (leftQuotientMap (A₀).principal z).out) =
      d (leftQuotientMap (A₀).principal z)
    rw [Quotient.out_eq]
  let E := quotientEquiv j hT hj D₀ ζ hζ dz
  have hp := quotient_measure j hT hj D₀ ζ hζ dz
  refine (hp.integrable_comp_of_integrable hi).congr (Filter.Eventually.of_forall fun q => ?_)
  have hq : E q = leftQuotientMap (A₀).principal (v q.out) :=
    congrArg E (Quotient.out_eq q).symm
  change (J) (E q).out * ((A₀).onKernel (E q).out : ℂ) = _
  erw [hq, he, CentralProjection.out_mk _ _ ha₀, datum_onKernel]

/-- Every lift computes the same intrinsic central integral and the
same sum of unramified characters with the correction coefficients. -/
theorem torusAt_lift (f : B.space)
    (hl : (A₀).project g = extend B.V (A₀).Z B.K (A₀).ζ f.val) :
    Y f = 1 / 4 * (∫ q : NormOneRationalQuotient ℚ T,
      (J) (v q.out) * (ζ q.out.val : ℂ) ∂probability ℚ T) ∧
    (∀ π : support e frame A₀ t B, π.val.Traceable dn g.val) ∧
    HasSum (fun π : support e frame A₀ t B => correction e frame π * π.val.character dn g.val)
      (Y f) := by
  refine ⟨(properAt_lift e frame A₀ t B ha₀ rfl f g hl).trans ?_,
    properAt_expansion e frame A₀ t B ha₀ rfl f g hl⟩
  exact congrArg ((1 / 4 : ℂ) * ·)
    (CentralTorus.projected j hT hj D₀ ζ hζ dz ha P S dn g.val
      (trivial e frame j hT hj ζ hζ ha dz))

/-- The torus integral on the level's linear lift needs no choice of a
quotient measure, a parabolic, or spectral data. -/
theorem torusAt_eq (f : B.space) :
    Y f = 1 / 4 * (∫ q : NormOneRationalQuotient ℚ T,
      (P).trace S dn (CentralLift.translate (v q.out) (B.lift f).val) *
        (ζ q.out.val : ℂ) ∂probability ℚ T) :=
  (torusAt_lift e frame j hT hj ζ hζ ha dz t B (B.lift f) f
    ((B.project_lift f).trans (B.adelic_apply f))).1

end Langlands.TraceFormula.Ordinary.RationalGLTwo
