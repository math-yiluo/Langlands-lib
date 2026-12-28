import Langlands.TraceFormula.Ordinary.CentralInduction
import Langlands.TraceFormula.Ordinary.InducingWeights
import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedFourier
import Langlands.Global.AdelicGroupPolish

/-! # Countability of discrete inducing classes and their radii -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.ProperLevi

universe w

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem countable_classes (T : TraceTerm.{0,0} (normOneSubgroup F G))
    (hs : TopologicalSpace.SeparableSpace T.E) : (Set.range T.classOf).Countable := by
  have : Countable T.Part := CanonicalSelectedFourier.countable_isotypicParts T.isometry
  exact Set.countable_range _

private theorem separable_induction {D : InductionData F G}
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M) :
    TopologicalSpace.SeparableSpace X.Space := by
  have : SFinite X.measure := by unfold InducingParabolic.measure inducedL2Measure; infer_instance
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (Lp ℂ 2 X.measure) := inferInstance
  unfold InducingParabolic.Space inducedHilbertSpace
  infer_instance

namespace DiscreteData

variable (D : DiscreteData.{w} F G)

theorem countable_aDisc : (Function.support D.aDisc).Countable := by
  have hm : (Set.range (mainTerm D.induction.hG).classOf).Countable := by
    apply countable_classes
    change TopologicalSpace.SeparableSpace (Lp ℂ 2 (canonicalMeasure F G))
    let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter D.induction.hG
    let : IsFiniteMeasure (canonicalMeasure F G) :=
      connectedReductiveQuotientFiniteVolume F G D.induction.hG _ _
        (isSplitComponent_canonicalRestrictionComponent F G)
    let : SecondCountableTopology (CanonicalQuotient F G) :=
      TopologicalSpace.Quotient.secondCountableTopology
        (LeftCosetSpace.isOpenQuotientMap_mk (canonicalRationalSubgroup F G)).isOpenMap
    let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
    infer_instance
  have hp (i : D.Pair) : (Set.range (D.terms.properTerm i).classOf).Countable :=
    countable_classes _ (separable_induction (D.geometry.P i.1))
  apply (hm.union (Set.countable_iUnion hp)).mono
  intro π hπ
  exact (D.occurs hπ).imp_right Set.mem_iUnion.mpr

/-- Radii of norm-one classes with nonvanishing discrete coefficient,
before imposing any central character or any compact level. -/
def discreteRadii : Set ℝ := {t | ∃ π ∈ Function.support D.aDisc, π ∈ D.atRadius t}

theorem countable_discreteRadii : D.discreteRadii.Countable := by
  have hu (π : UnitaryClass.{0,0} (normOneSubgroup F G)) :
      {t | π ∈ D.atRadius t}.Subsingleton :=
    fun _ ht _ hu => radiusSet_unique D.induction.hG D.frame ht hu
  apply (D.countable_aDisc.biUnion (fun π _ => (hu π).countable)).mono
  rintro t ⟨π, hπ, ht⟩
  exact Set.mem_iUnion₂.mpr ⟨π, hπ, ht⟩

end DiscreteData

namespace DiscreteComponent

attribute [local instance] haar

variable (D : DiscreteComponent.{w} F G) (t : ℝ)

theorem countable_unrestricted : (D.unrestricted t).Countable :=
  D.data.countable_aDisc.mono fun _ h => h.2

theorem countable_support : (D.support t).Countable :=
  (D.countable_unrestricted t).mono fun _ h => h.1

theorem no_unrestricted (ht : t ∉ D.data.discreteRadii) : IsEmpty (D.unrestricted t) :=
  ⟨fun π => ht ⟨π.val, π.property.2, π.property.1⟩⟩

theorem discreteAt_zero (L : D.A.Level) (f : L.space) (he : D.Estimated t (L.lift f))
    (ht : t ∉ D.data.discreteRadii) : D.discreteAt t L f = 0 := by
  have : IsEmpty (D.support t) :=
    ⟨fun π => (D.no_unrestricted t ht).false ⟨π.val, π.property.1⟩⟩
  rw [← (D.expansion t L f he).tsum_eq]
  exact tsum_empty

theorem countable_spherical (L : D.A.Level) : Countable (D.Spherical t L) := by
  have := (D.countable_support t).to_subtype
  unfold Spherical
  infer_instance

theorem countable_disc {L : D.A.Level} (R : D.LocalLabels t L) : R.disc.Countable := by
  have := D.countable_spherical t L
  exact Set.countable_range R.inside

end DiscreteComponent

namespace LeviInputs.Level.GlobalLabels

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar

variable {S : LeviSystem F} {B : LeviInputs S} {L : B.Level}
  [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}} {t : ℝ}
  (C : GlobalLabels.{w} P t)

theorem countable (M : S.Levi) : Countable (C.Spherical M) :=
  (C.component M).countable_spherical t (C.level M)

theorem countable_fibre {M : S.Levi} (ρ : P.disc M) : Countable (C.Fibre ρ) := by
  have := (C.component M).countable_spherical t (C.level M)
  unfold Fibre DiscreteComponent.LocalLabels.Fibre
  infer_instance

end LeviInputs.Level.GlobalLabels

end Langlands.TraceFormula.Ordinary
