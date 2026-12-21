import Langlands.TraceFormula.Ordinary.Normalized
import Langlands.BaseChange.TraceDistributionHaarScaling
import Langlands.Global.AdelicNormOneHaarRightInvariantProof

/-! # Haar scale of ordinary height coordinates and the norm-one quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary.ordinaryDatum

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete

universe u

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G) {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] (e : RealCharacterDual F G ≃L[ℝ] A)
  [MeasurableSpace A] [BorelSpace A]

local notation "H" => AdelicGroupPoints F G
local notation "N" => normOneSubgroup F G
local notation "dn" => (Measure.haar : Measure N)
local notation "dg" => (Measure.haar : Measure H)

/-- Product of the library norm-one Haar and height volume, in adelic coordinates. -/
def productHaar : Measure H :=
  ((dn).prod (volume : Measure A)).map (fun p => p.1.val * (ordinaryDatum hG e).lift p.2)

instance productHaar_isHaar : (productHaar hG e).IsHaarMeasure := by
  let : MeasurableSpace (Multiplicative A) := ‹MeasurableSpace A›
  let : BorelSpace (Multiplicative A) := ‹BorelSpace A›
  let m : Measure (Multiplicative A) := (volume : Measure A)
  have hm : m.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure A))
      toIsOpenPosMeasure := inferInstanceAs (Measure.IsOpenPosMeasure (volume : Measure A))
      map_mul_left_eq_self := fun x => (measurePreserving_add_left (volume : Measure A) x.toAdd).map_eq }
  let S := (ordinaryDatum hG e).split
  have aux (K : Subgroup H) (hK : S.h.toMonoidHom.ker = K) (dk : Measure K)
      [dk.IsHaarMeasure] : ((dk.prod m).map (fun p => p.1.val * S.z p.2)).IsHaarMeasure := by
    subst K
    have hc : IsClosed (S.h.toMonoidHom.ker : Set H) := isClosed_singleton.preimage S.h.continuous
    let : LocallyCompactSpace S.h.toMonoidHom.ker := hc.locallyCompactSpace
    exact S.coordinates.isHaarMeasure_map (dk.prod m)
  exact aux N (ker_split hG e) dn

/-- The multiplier on the norm-one Haar that matches the fixed adelic Haar. -/
def haarFactor : ℝ≥0 := Measure.haarScalarFactor dg (productHaar hG e)

theorem haarFactor_pos : 0 < haarFactor hG e :=
  Measure.haarScalarFactor_pos_of_isHaarMeasure _ _

theorem haar_eq : dg = haarFactor hG e • productHaar hG e :=
  Measure.isMulLeftInvariant_eq_smul _ _

/-- The norm-one coordinate measure for the fixed height volume. -/
def fibreHaar : Measure N := haarFactor hG e • dn

instance fibreHaar_isHaar : (fibreHaar hG e).IsHaarMeasure :=
  Measure.IsHaarMeasure.nnreal_smul dn (haarFactor_pos hG e).ne'

theorem measurePreserving_mul_lift :
    MeasurePreserving (fun p : N × A => p.1.val * (ordinaryDatum hG e).lift p.2)
      ((fibreHaar hG e).prod volume) dg := by
  have hm : Measurable (fun p : N × A => p.1.val * (ordinaryDatum hG e).lift p.2) :=
    (continuous_subtype_val.comp continuous_fst |>.mul
      ((ordinaryDatum hG e).continuous_lift.comp continuous_snd)).measurable
  refine ⟨hm, ?_⟩
  rw [fibreHaar, Measure.prod_smul_left, Measure.map_smul _ hm.aemeasurable]
  exact (haar_eq hG e).symm

/-- A normalized height slice obtained by inclusion of the norm-one subgroup. -/
def normOneSlice : Slice (ordinaryDatum hG e) where
  measure := (fibreHaar hG e).map (Subtype.val : N → H)
  sfinite := by unfold fibreHaar; infer_instance
  zero := by
    apply (ae_map_iff measurable_subtype_coe.aemeasurable (p := fun g =>
      (ordinaryDatum hG e).height g = 0) (by
        simp only [height]
        exact measurableSet_eq_fun (e.continuous.comp (continuous_characterLog F G)).measurable
          measurable_const)).2
    exact Filter.Eventually.of_forall fun x => (height_eq_zero_iff hG e _).mpr x.property
  product := by
    have hp : MeasurePreserving (Subtype.val : N → H) (fibreHaar hG e)
        ((fibreHaar hG e).map Subtype.val) := ⟨measurable_subtype_coe, rfl⟩
    have hp' := hp.prod (MeasurePreserving.id (volume : Measure A))
    have hm : Measurable (fun p : H × A => p.1 * (ordinaryDatum hG e).lift p.2) :=
      measurable_fst.mul ((ordinaryDatum hG e).continuous_lift.measurable.comp measurable_snd)
    refine ⟨hm, ?_⟩
    rw [← hp'.map_eq, Measure.map_map hm hp'.measurable]
    exact (measurePreserving_mul_lift hG e).map_eq

theorem integral_normOneSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : H → E) (hf : AEStronglyMeasurable f (normOneSlice hG e).measure) :
    ∫ g, f g ∂(normOneSlice hG e).measure =
      haarFactor hG e • ∫ n : N, f n.val ∂dn := by
  change ∫ g, f g ∂(fibreHaar hG e).map (Subtype.val : N → H) = _
  rw [integral_map measurable_subtype_coe.aemeasurable hf, fibreHaar,
    integral_smul_nnreal_measure]

/-- The rational quotient with counting measure retains the same scalar. -/
theorem fibreHaar_compatible : IsCompatible (rationalNormOneSubgroup F G)
    (fibreHaar hG e) Measure.count (haarFactor hG e • normOneRationalQuotientHaarMeasure F G) := by
  have : (dn).IsMulRightInvariant := normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  exact (normOneRationalQuotientHaarMeasure_isCompatible F G).smul_ambient
    (haarFactor_pos hG e).ne'

theorem map_quotient :
    Measure.map (normOneToQuotient F G (canonicalRestrictionTorus F G)
      (canonicalRestrictionComponent F G))
      (haarFactor hG e • normOneRationalQuotientHaarMeasure F G) =
        haarFactor hG e • canonicalMeasure F G := by
  rw [Measure.map_smul _ (measurable_normOneToQuotient F G _ _).aemeasurable]
  rfl

end Langlands.TraceFormula.Ordinary.ordinaryDatum
