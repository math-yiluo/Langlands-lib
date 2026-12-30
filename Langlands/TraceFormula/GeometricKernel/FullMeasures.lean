import Langlands.TraceFormula.GeometricKernel.FullCentralizer
import Langlands.TraceFormula.GeometricKernel.EllipticOrbital
import Langlands.Global.AdelicPositiveImageClosed
import Langlands.Analysis.Local.ProductQuotientMeasures

/-! # Weil measures on the full adelic twisted orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open BaseChange GroupScheme Global AdelicGroupPoints RestrictionSplitCentre QuotientIntegration

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G) (θ : G ≅ G)

local notation "A" => AdelicGroupPoints F G
local notation "Z" => canonicalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "U" => fixedPositiveCentre θ
local notation "μZ" => positiveCentreHaarMeasure F G hG

attribute [local instance] leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace

theorem isClosed_positiveCentre : IsClosed (Z : Set (A)) := by
  rw [canonicalSubgroup_eq_imageSubgroup]
  have hs := (isSplitComponent_canonicalComponent F G).1.1
  let : IsClosedImmersion (canonicalComponent F G).hom.hom.left := hs.2
  let : IsAffine (canonicalTorus F G).X.left :=
    isAffine_of_isAffineHom (canonicalComponent F G).hom.hom.left
  exact PositiveRealTorus.isClosed_imageSubgroup F G _ _

theorem positiveCentre_comm (x y : Z) : x * y = y * x :=
  Subtype.ext (Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G y.property) x.val)

theorem fixedCentre_right (mU : Measure (U)) [mU.IsHaarMeasure] : mU.IsMulRightInvariant := by
  refine ⟨fun x => ?_⟩
  have he : (fun y : U => y * x) = fun y => x * y := funext fun y =>
    Subtype.ext (positiveCentre_comm y.val x.val)
  rw [he,map_mul_left_eq_self]

/-- Choice of Haar on the fixed positive centre and the corresponding
measure on the quotient of the whole positive centre. -/
structure CentreMeasures where
  fixed : Measure (U)
  haar : fixed.IsHaarMeasure
  moving : Measure (LeftQuotient (U))
  compatible :
    letI := haar
    letI := fixedCentre_right θ fixed
    IsCompatible (U) (μZ) fixed moving

local notation "R" => CentreMeasures hG θ

theorem exists_centreMeasures (mU : Measure (U)) [mU.IsHaarMeasure] :
    ∃ T : R, T.fixed = mU := by
  let : LocallyCompactSpace (Z) := (isClosed_positiveCentre (G := G)).locallyCompactSpace
  let : LocallyCompactSpace (U) := (isClosed_fixedPositiveCentre θ).locallyCompactSpace
  let : PolishSpace (Z) := (isClosed_positiveCentre (G := G)).polishSpace
  let : PolishSpace (U) := (isClosed_fixedPositiveCentre θ).polishSpace
  have : (μZ).IsMulRightInvariant := ⟨fun x => by
    have he : (fun y : Z => y * x) = fun y => x * y := funext fun y => positiveCentre_comm y x
    rw [he,map_mul_left_eq_self]⟩
  have := fixedCentre_right θ mU
  obtain ⟨ν,hν⟩ := compatibleMeasureExists (U) (isClosed_fixedPositiveCentre θ) (μZ) mU
  exact ⟨⟨mU,inferInstance,ν,hν⟩,rfl⟩

theorem nonempty_centreMeasures : Nonempty (R) := by
  let : LocallyCompactSpace (Z) := (isClosed_positiveCentre (G := G)).locallyCompactSpace
  let : LocallyCompactSpace (U) := (isClosed_fixedPositiveCentre θ).locallyCompactSpace
  obtain ⟨T,_⟩ := exists_centreMeasures hG θ Measure.haar
  exact ⟨T⟩

variable {hG θ} {d : AdelicGroupPoints.rationalSubgroup F G} (T : CentreMeasures hG θ)
  (M : OrbitalMeasures θ d)

local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint d)
local notation "B" => twistedCentralizer (adelicPointsIso F θ) d.val
local notation "P" => adelicCentreProduct hG
local notation "e" => fullCentralizerProduct hG θ d
local notation "f" => fullOrbitProduct hG θ d

/-- The full centralizer carries the product normalization under multiplication. -/
def CentreMeasures.fullCentralizerMeasure : Measure (B) :=
  Measure.map (e) (T.fixed.prod M.centralizer)

/-- The full orbit carries the product normalization under the orbit homeomorphism. -/
def CentreMeasures.fullOrbitMeasure : Measure (LeftQuotient (B)) :=
  Measure.map (f) (T.moving.prod M.orbital)

private theorem fixed_sigmaFinite : SigmaFinite T.fixed := by
  let : LocallyCompactSpace (Z) := (isClosed_positiveCentre (G := G)).locallyCompactSpace
  let : LocallyCompactSpace (U) := (isClosed_fixedPositiveCentre θ).locallyCompactSpace
  let : PolishSpace (Z) := (isClosed_positiveCentre (G := G)).polishSpace
  let : PolishSpace (U) := (isClosed_fixedPositiveCentre θ).polishSpace
  have := T.haar
  infer_instance

private theorem centralizer_sigmaFinite : SigmaFinite M.centralizer := by
  have hC := isClosed_twistedCentralizer _ (continuous_normOneTwist θ) (normOnePoint d)
  let : LocallyCompactSpace (C) := hC.locallyCompactSpace
  let : PolishSpace (C) := hC.polishSpace
  have := M.finiteOnCompacts
  infer_instance

instance CentreMeasures.fullCentralizerMeasure_right :
    (T.fullCentralizerMeasure M).IsMulRightInvariant := by
  have := T.haar
  have := fixedCentre_right θ T.fixed
  have := M.rightInvariant
  have := fixed_sigmaFinite T
  have := centralizer_sigmaFinite M
  let : SecondCountableTopology (Z) := TopologicalSpace.Subtype.secondCountableTopology (Z : Set (A))
  let : SecondCountableTopology (U) := TopologicalSpace.Subtype.secondCountableTopology (U : Set (Z))
  exact isMulRightInvariant_map (e) (T.fixed.prod M.centralizer)

set_option maxHeartbeats 2200000 in
/-- The transported measures satisfy the Weil identity for the chosen
ambient Haar measure on the full group of adeles. -/
theorem CentreMeasures.fullOrbitMeasure_compatible :
    IsCompatible (B) Measure.haar (T.fullCentralizerMeasure M) (T.fullOrbitMeasure M) := by
  let : LocallyCompactSpace (Z) := (isClosed_positiveCentre (G := G)).locallyCompactSpace
  let : PolishSpace (Z) := (isClosed_positiveCentre (G := G)).polishSpace
  have := T.haar
  have := fixedCentre_right θ T.fixed
  have := M.rightInvariant
  have := M.finiteOnCompacts
  have := fixed_sigmaFinite T
  have := centralizer_sigmaFinite M
  have hC := isClosed_twistedCentralizer _ (continuous_normOneTwist θ) (normOnePoint d)
  let : SecondCountableTopology (U) := TopologicalSpace.Subtype.secondCountableTopology (U : Set (Z))
  let := (leftQuotient_isOpenQuotientMap (U)).secondCountableTopology
  let j := prodSubgroupHomeomorph (U) (C)
  let k := leftQuotientProdHomeomorph (U) (C)
  let ec := j.trans (e)
  let eq := k.trans (f)
  have hc : ∀ a : Subgroup.prod (U) (C), (ec a).val = P a.val := by
    intro a
    rw [adelicCentreProduct_apply]
    exact fullCentralizerProduct_apply hG θ d (j a)
  have hq : ∀ a : (Z) × (H), eq (Quotient.mk _ a) = Quotient.mk _ (P a) := by
    intro a
    rw [adelicCentreProduct_apply]
    exact fullOrbitProduct_mk hG θ d a.1 a.2
  have hp := productQuotientMeasure_isCompatible (U) (C) T.fixed M.centralizer
    (isClosed_fixedPositiveCentre θ) hC (μZ) Measure.haar T.moving M.orbital
    T.compatible M.orbital_compatible
  have ht := isCompatible_map_equiv (P) _ (B) ec hc eq hq _ _ _ hp
  have hj : ec ∘ j.symm = (e) := funext fun x => congrArg (e) (j.apply_symm_apply x)
  have hk : eq ∘ k.symm = (f) := funext fun x => congrArg (f) (k.apply_symm_apply x)
  have hmc : Measurable ec := ec.continuous.measurable
  have hmj : Measurable j.symm := j.symm.continuous.measurable
  have hsub : Measure.map ec (productSubgroupMeasure (U) (C) T.fixed M.centralizer) =
      T.fullCentralizerMeasure M := by
    unfold productSubgroupMeasure
    rw [Measure.map_map hmc hmj,hj]
    rfl
  have horb : Measure.map eq (productQuotientMeasure (U) (C) T.moving M.orbital) =
      T.fullOrbitMeasure M := by
    unfold productQuotientMeasure
    rw [Measure.map_map eq.continuous.measurable k.symm.continuous.measurable,hk]
    rfl
  rw [(measurePreserving_adelicCentreProduct hG).map_eq,horb] at ht
  have transport {m n : Measure (B)} [m.IsMulRightInvariant] [n.IsMulRightInvariant]
      (h : m = n) (hm : IsCompatible (B) Measure.haar m (T.fullOrbitMeasure M)) :
      IsCompatible (B) Measure.haar n (T.fullOrbitMeasure M) := by
    subst n
    exact hm
  have := isMulRightInvariant_map ec (productSubgroupMeasure (U) (C) T.fixed M.centralizer)
  exact transport hsub ht

end Langlands.TraceFormula.GeometricKernel.Adelic
