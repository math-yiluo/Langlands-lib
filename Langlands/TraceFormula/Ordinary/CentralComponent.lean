import Langlands.TraceFormula.Ordinary.CentralTorusAverage
import Langlands.TraceFormula.Ordinary.TraceHaar
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.Representation.Exponents.LeviNormalizerBridge
import Langlands.Global.EisensteinConstantTerm.Points

/-! # The component for a central torus with the split Haar normalization -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary.CentralTorus

open CentralFibre

universe w

variable {F : Type} [Field F] [NumberField F]
  {G T : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (B : DiscreteData.{w} F G) (j : T ⟶ G) (hj : IsCentral j)

include hj in
/-- Central rational points belong to each rational Levi, by the centralizer
realization of the Levi of the inducing parabolic. -/
theorem rational_in_levi (l : B.Index) (q : RationalGroupPoints F T) :
    AdelicGroupPoints.map F T G j (rational F T q) ∈ (B.levi l).MF := by
  let X := B.parabolics.P l
  let := X.r.isCompatible.levi.isConnectedReductive.isAffineHom
  have he := X.r.isCompatible.splitComponent.torusCentralizer_comp_eq_of_parabolicDynamic
    parabolicDynamic B.induction.hG X.r.isCompatible.parabolic X.r.isCompatible.levi
  have hm := center_le_torusCentralizer (X.a ≫ X.l ≫ X.p) _ (hj _ q)
  rw [he] at hm
  obtain ⟨m, hm⟩ := SubgroupFunctor.mem_range.mp hm
  refine ⟨m, ?_⟩
  change AdelicGroupPoints.map F _ G (X.l ≫ X.p) (rational F _ m) = _
  rw [map_rational, map_rational]
  exact congrArg (rational F G) hm

variable [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsClosedImmersion j.hom.hom.left]
  (hT : IsTorus T) (D : TestCompacts F G) (ζ : AdelicGroupPoints F T →* Circle)
  (hζ : Continuous ζ) (dz : Measure (normOneSubgroup F T)) [dz.IsHaarMeasure]

local notation "A₀" => datum j hT hj D ζ hζ dz

/-- Principal points of the embedded norm-one torus act trivially on all
inducing spaces by rational Levi invariance. -/
theorem principal_in_levi (l : B.Index) (z : (A₀).principal) :
    z.val.val.val ∈ (B.levi l).MF := by
  obtain ⟨x, hx⟩ := (kernelEquiv j hT hj).surjective z.val
  have hm : mapNormOne F T G j x ∈ rationalNormOneSubgroup F G := by
    change (kernelEquiv j hT hj x).val ∈ rationalNormOneSubgroup F G
    rw [hx]
    exact z.property
  obtain ⟨q, hq⟩ := (principal_iff j x).mp hm
  rw [← hx]
  change AdelicGroupPoints.map F T G j x.val ∈ _
  rw [← hq]
  exact rational_in_levi B j hj l q

variable (ha : ∀ q, ζ (rational F T q) = 1)

/-- Equip the trace family with the torus character, the fibre Haar measure,
the principal probability and the compatible ambient quotient measure. -/
def component : DiscreteComponent.{w} F G := by
  letI := borel (LeftQuotient (A₀).principal)
  letI : BorelSpace (LeftQuotient (A₀).principal) := ⟨rfl⟩
  letI := borel (LeftQuotient (kernel (A₀).Z))
  letI : BorelSpace (LeftQuotient (kernel (A₀).Z)) := ⟨rfl⟩
  exact {
    data := B
    A := A₀
    automorphic := automorphic j hT hj D ζ hζ dz ha
    in_levi := principal_in_levi B j hj hT D ζ hζ dz
    dg := ordinaryDatum.fibreHaar B.induction.hG B.coordinates
    dq := CentralDatum.principalProbability (A₀)
    right := CentralDatum.principalProbability_right (A₀)
    dbar := CentralDatum.ambientQuotient (A₀) B.induction.hG B.coordinates
    compatible := CentralDatum.ambientQuotient_compatible (A₀) B.induction.hG B.coordinates }

local notation "C₀" => component B j hj hT D ζ hζ dz ha

theorem component_data : (C₀).data = B := rfl

theorem component_datum : (C₀).A = A₀ := rfl

theorem component_fibreFactor : (C₀).fibreFactor B.coordinates = 1 :=
  Measure.haarScalarFactor_self (ordinaryDatum.fibreHaar B.induction.hG B.coordinates)

variable (t : ℝ) (g : D.normOne)

local notation "dn" => ordinaryDatum.fibreHaar B.induction.hG B.coordinates
local notation "v" => kernelEquiv j hT hj
local notation "J" => fun z : kernel (CentralDatum.Z A₀) =>
  DiscreteData.trace B t dn (CentralLift.translate z (Subtype.val g))

include ha in
private theorem trace_principal (r : (A₀).principal) (z : kernel (A₀).Z) :
    (J) (r.val * z) = (J) z := by
  unfold DiscreteData.trace TraceFamily.trace
  refine Finset.sum_congr rfl fun i _ => congrArg (B.family.weight i * ·) ?_
  exact (B.family.term i).trace_principal (B.atRadius t) dn g.val (A₀).principal
    (A₀).central_kernel ((C₀).trivialOn i) r z

/-- The central average of the entire trace on the intrinsic torus quotient. -/
theorem component_projected :
    (C₀).projected t g = ∫ q : NormOneRationalQuotient F T,
      (J) (v q.out) * (ζ q.out.val : ℂ) ∂probability F T := by
  let := borel (LeftQuotient (A₀).principal)
  let : BorelSpace (LeftQuotient (A₀).principal) := ⟨rfl⟩
  exact average j hT hj D ζ hζ dz ha J (trace_principal B j hj hT D ζ hζ dz ha t g)

theorem component_integrable (he : (C₀).Estimated t g) :
    Integrable (fun q : NormOneRationalQuotient F T => (J) (v q.out) * (ζ q.out.val : ℂ))
      (probability F T) := by
  let := borel (LeftQuotient (A₀).principal)
  let : BorelSpace (LeftQuotient (A₀).principal) := ⟨rfl⟩
  have hi : Integrable (fun q : LeftQuotient (A₀).principal =>
      (J) q.out * ((A₀).onKernel q.out : ℂ)) (A₀).principalProbability :=
    ((C₀).projected_expansion t g he).1
  let d := descend (A₀).principal J (trace_principal B j hj hT D ζ hζ dz ha t g)
  have heq (z : kernel (A₀).Z) : (J) (leftQuotientMap (A₀).principal z).out = (J) z := by
    change d (Quotient.mk _ (leftQuotientMap (A₀).principal z).out) =
      d (leftQuotientMap (A₀).principal z)
    rw [Quotient.out_eq]
  let E := quotientEquiv j hT hj D ζ hζ dz
  have hp := quotient_measure j hT hj D ζ hζ dz
  refine (hp.integrable_comp_of_integrable hi).congr (Filter.Eventually.of_forall fun q => ?_)
  have hq : E q = leftQuotientMap (A₀).principal (v q.out) :=
    congrArg E (Quotient.out_eq q).symm
  change (J) (E q).out * ((A₀).onKernel (E q).out : ℂ) = _
  erw [hq, heq, CentralProjection.out_mk _ _ (automorphic j hT hj D ζ hζ dz ha), datum_onKernel]

end Langlands.TraceFormula.Ordinary.CentralTorus
