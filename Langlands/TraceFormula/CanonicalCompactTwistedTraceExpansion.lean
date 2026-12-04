import Langlands.TraceFormula.CompactTwistedTraceGeometry
import Langlands.TraceFormula.CanonicalCompactTraceExpansion
import Langlands.TraceFormula.L2Factorization.AdelicSetting
import Langlands.Global.AdelicPrincipalQuotientProduct

/-! # The finite twisted trace on a canonical compact quotient -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 3000
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CompactlySupported CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration

namespace Langlands.TraceFormula

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

local notation "H" => AdelicGroupPoints F G
local notation "N" => normOneSubgroup F G
local notation "ΓN" => rationalNormOneSubgroup F G
local notation "ΓC" => canonicalRationalSubgroup F G
local notation "μN" => (Measure.haar : Measure N)
local notation "νN" => normOneRationalQuotientHaarMeasure F G
local notation "νC" => canonicalMeasure F G
local notation "A₀" => intrinsicSubgroup F (canonicalTorus F G)
local notation "μA" => intrinsicCentreHaarMeasure F G hG
local notation "d" => intrinsicNormOneDecomposition F G hG

private def normOneMeasurableEquiv : NormOneRationalQuotient F G ≃ᵐ CanonicalQuotient F G :=
  haveI := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  (canonicalNormOneQuotientHomeomorph F G hG).toMeasurableEquiv

private theorem normOneMeasurableEquiv_mk (x : N) :
    normOneMeasurableEquiv F G hG (LeftCosetSpace.mk ΓN x) =
      LeftCosetSpace.mk ΓC x.val := by
  change canonicalNormOneQuotientHomeomorph F G hG (LeftCosetSpace.mk ΓN x) = _
  rw [coe_canonicalNormOneQuotientHomeomorph, normOneToQuotient_mk]

private theorem measurePreserving_normOneMeasurableEquiv :
    MeasurePreserving (normOneMeasurableEquiv F G hG) νN νC :=
  measurePreserving_canonicalNormOneQuotientHomeomorph F G hG

private theorem compMeasurePreserving_congr {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μX : Measure X} {νY : Measure Y} {f g : X → Y}
    (hf : MeasurePreserving f μX νY) (hg : MeasurePreserving g μX νY)
    (h : f = g) (v : Lp ℂ 2 νY) :
    Lp.compMeasurePreserving f hf v = Lp.compMeasurePreserving g hg v := by
  subst g
  rfl

local notation "j" => normOneMeasurableEquiv F G hG
local notation "hj" => measurePreserving_normOneMeasurableEquiv F G hG

/-- The canonical norm-one average as a continuous compactly supported test. -/
def canonicalNormOneTest (f : C_c(H, ℂ)) : C_c(N, ℂ) := by
  haveI := canonical_finiteIndex F G hG
  haveI : (μA).IsHaarMeasure := intrinsicPositiveHaarMeasure_isHaarMeasure F G
    (canonicalTorus F G) (canonicalComponent F G)
    (canonical_characterRestrict_injective F G centralSplitTorusCharacter hG)
    (isSplitComponent_canonicalComponent F G).1.2
    (isSplitComponent_canonicalComponent F G).1.1.1
  let fprod : C_c(A₀ × N, ℂ) :=
    ⟨⟨fun p => f (d p), f.continuous.comp (d).continuous⟩,
      f.hasCompactSupport.comp_homeomorph (d).toHomeomorph⟩
  exact compactIntegralFullFactor A₀ μA fprod

@[simp] theorem canonicalNormOneTest_apply (f : C_c(H, ℂ)) (n : N) :
    canonicalNormOneTest F G hG f n = canonicalNormOneAverage F G hG f n := rfl

section Twist

variable (θ : AdelicGroupPoints F G ≃ₜ* AdelicGroupPoints F G)
  (hN : ∀ x : AdelicGroupPoints F G, θ x ∈ normOneSubgroup F G ↔ x ∈ normOneSubgroup F G)
  (hC : ∀ x : AdelicGroupPoints F G,
    θ x ∈ canonicalRationalSubgroup F G ↔ x ∈ canonicalRationalSubgroup F G)

local notation "θN" => subgroupAutomorphism N θ hN
local notation "θhom" => MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv θN)

variable (hR : ∀ x : normOneSubgroup F G,
    subgroupAutomorphism (normOneSubgroup F G) θ hN x ∈ rationalNormOneSubgroup F G ↔
      x ∈ rationalNormOneSubgroup F G)
  (hθν : MeasurePreserving
    (quotientAutomorphism (rationalNormOneSubgroup F G)
      (subgroupAutomorphism (normOneSubgroup F G) θ hN) hR).symm
    (normOneRationalQuotientHaarMeasure F G) (normOneRationalQuotientHaarMeasure F G))

local notation "tC" => quotientAutomorphism ΓC θ hC
local notation "tN" => quotientAutomorphism ΓN θN hR

private theorem inverseTwist_commutes (q : NormOneRationalQuotient F G) :
    (tC).symm (j q) = j ((tN).symm q) := by
  obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective ΓN q
  change (tC).symm (j (Quotient.mk _ x)) = j ((tN).symm (Quotient.mk _ x))
  simp only [quotientAutomorphism_symm_mk]
  change (tC).symm (j (LeftCosetSpace.mk ΓN x)) = j (LeftCosetSpace.mk ΓN ((θN).symm x))
  rw [normOneMeasurableEquiv_mk, normOneMeasurableEquiv_mk]
  rfl

include hG hN hR hθν in
/-- Norm-one quotient measure invariance transfers to the canonical split-centre quotient. -/
theorem measurePreserving_canonicalQuotientAutomorphism_symm :
    MeasurePreserving (tC).symm νC νC := by
  have heq : ((tC).symm : CanonicalQuotient F G → CanonicalQuotient F G) =
      j ∘ ((tN).symm ∘ (j).symm) := by
    funext q
    obtain ⟨p, rfl⟩ := (j).surjective q
    simpa only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] using
      inverseTwist_commutes F G hG θ hN hC hR p
  rw [heq]
  exact (hj).comp (hθν.comp (MeasurePreserving.symm j hj))

/-- On the canonical quotient the twist is pullback along the inverse adelic automorphism,
composed on the left with the integrated right regular action. -/
def canonicalTwistedIntegratedAction (f : H → ℂ) (hf : Integrable f (Measure.haar : Measure H)) :
    Lp ℂ 2 νC →L[ℂ] Lp ℂ 2 νC :=
  (canonicalIntegratedAction F G hG f hf).comp
    (twistOperator ΓC θ hC νC
      (measurePreserving_canonicalQuotientAutomorphism_symm F G hG θ hN hC hR hθν))

private theorem translate_split (a : A₀) (n : N) (q : NormOneRationalQuotient F G) :
    LeftCosetSpace.rightTranslate ΓC (d (a, n)) (j q) =
      j (rightTranslate ΓN n q) := by
  obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective ΓN q
  change LeftCosetSpace.rightTranslate ΓC (d (a, n)) (j (LeftCosetSpace.mk ΓN x)) =
    j (LeftCosetSpace.mk ΓN (x * n))
  rw [normOneMeasurableEquiv_mk, LeftCosetSpace.rightTranslate_mk, normOneMeasurableEquiv_mk]
  let c := positiveCentreEquiv F G hG a
  change LeftCosetSpace.mk ΓC (x.val * (c.val * n.val)) =
    LeftCosetSpace.mk ΓC (x.val * n.val)
  have hcomm := positivePointMap_commute F G (canonicalTorus F G) (canonicalComponent F G)
    (isSplitComponent_canonicalComponent F G).1.2 a x.val
  change Commute c.val x.val at hcomm
  rw [← mul_assoc, ← hcomm.eq, mul_assoc]
  exact LeftCosetSpace.mk_subgroup_mul ΓC
    ⟨c.val, subgroup_le_rationalSubgroup F G (canonicalRestrictionTorus F G)
      (canonicalRestrictionComponent F G) c.property⟩ _

/-- The canonical twisted trace has the finite geometric expansion on the norm-one group.
The automorphism may act nontrivially on the positive split centre. -/
theorem canonicalCompactTwistedTraceExpansion
    (hcomp : CompactSpace (NormOneRationalQuotient F G)) (f : H → ℂ)
    (hf : IsAdelicTestFunction F G f) (hfI : Integrable f (Measure.haar : Measure H)) :
    let A := canonicalTwistedIntegratedAction F G hG θ hN hC hR hθν f hfI
    let fC : C_c(H, ℂ) := ⟨⟨f, hf.1.1⟩, hf.2.1⟩
    let fOne := canonicalNormOneTest F G hG fC
    IsTraceClass A ∧ ∃ r : ContributingTwistedClasses ΓN θhom fOne,
      SimpleTraceGeometricExpansion ΓN θhom μN fOne (operatorTrace A) r.representative := by
  intro A fC fOne
  let : (μN).IsMulRightInvariant := normOneHaarRightInvariant F G hG.smooth hG.connectedSpace
  let : CompactSpace (LeftQuotient ΓN) := hcomp
  let : DiscreteTopology ΓN := rationalNormOneSubgroup_discreteTopology F G
  let : T2Space (LeftQuotient ΓN) := leftQuotient_t2Space ΓN Subgroup.isClosed_of_discreteTopology
  let hν := normOneRationalQuotientHaarMeasure_isCompatible F G
  let : (νN).Regular := hν.regular
  let π := quotientRightRegular ΓN νN hν.right_invariant
  let R := L2Factorization.Rb F G hG
  let hRight := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG
  let U : Lp ℂ 2 νC →L[ℂ] Lp ℂ 2 νN :=
    (Lp.compMeasurePreservingₗᵢ ℂ j hj).toContinuousLinearMap
  let V : Lp ℂ 2 νN →L[ℂ] Lp ℂ 2 νC :=
    (Lp.compMeasurePreservingₗᵢ ℂ (j).symm (MeasurePreserving.symm j hj)).toContinuousLinearMap
  let ROne := integratedIsometricAction μN π
    (norm_quotientRightRegular_apply ΓN νN hν.right_invariant)
    (aestronglyMeasurable_quotientRightRegular_apply ΓN νN hν.right_invariant μN) fOne
    (fOne.continuous.integrable_of_hasCompactSupport fOne.hasCompactSupport)
  let B := ROne.comp (twistOperator ΓN θN hR νN hθν)
  have hUV (w : Lp ℂ 2 νN) : U (V w) = w := by
    change Lp.compMeasurePreserving j hj
        (Lp.compMeasurePreserving (j).symm (MeasurePreserving.symm j hj) w) = w
    rw [← Lp.compMeasurePreserving_comp_apply,
      compMeasurePreserving_congr _ (MeasurePreserving.id _) (j).symm_comp_self]
    exact Lp.compMeasurePreserving_id_apply w
  have hVU (v : Lp ℂ 2 νC) : V (U v) = v := by
    change Lp.compMeasurePreserving (j).symm (MeasurePreserving.symm j hj)
        (Lp.compMeasurePreserving j hj v) = v
    rw [← Lp.compMeasurePreserving_comp_apply,
      compMeasurePreserving_congr _ (MeasurePreserving.id _) (j).self_comp_symm]
    exact Lp.compMeasurePreserving_id_apply v
  have hTwist (v : Lp ℂ 2 νC) :
      U (twistOperator ΓC θ hC νC
        (measurePreserving_canonicalQuotientAutomorphism_symm F G hG θ hN hC hR hθν) v) =
      twistOperator ΓN θN hR νN hθν (U v) := by
    change Lp.compMeasurePreserving j hj (Lp.compMeasurePreserving (tC).symm _ v) =
      Lp.compMeasurePreserving (tN).symm hθν (Lp.compMeasurePreserving j hj v)
    rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
    exact compMeasurePreserving_congr _ _ (funext (inverseTwist_commutes F G hG θ hN hC hR)) v
  have hRightSplit (a : A₀) (n : N) (v : Lp ℂ 2 νC) :
      U (R (d (a, n)) v) = π n (U v) := by
    change Lp.compMeasurePreserving j hj (Lp.compMeasurePreserving
      (LeftCosetSpace.rightTranslate ΓC (d (a, n))) (hRight (d (a, n))) v) =
      Lp.compMeasurePreserving (rightTranslate ΓN n) (hν.right_invariant n)
        (Lp.compMeasurePreserving j hj v)
    rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
    exact compMeasurePreserving_congr _ _ (funext (translate_split F G hG a n)) v
  have hIntegrated (v : Lp ℂ 2 νC) :
      U (canonicalIntegratedAction F G hG f hfI v) = ROne (U v) := by
    let k (g : H) := f g • R g v
    let l (g : H) := U (k g)
    have hk : Integrable k (Measure.haar : Measure H) :=
      isometricActionIntegrand_integrable Measure.haar R (norm_canonicalL2RightAction hG)
        (fun v => (continuous_canonicalL2RightAction_orbit hG v).aestronglyMeasurable) f hfI v
    have hd := measurePreserving_intrinsicNormOneDecomposition F G hG
    have hprod : Integrable (fun p => l (d p)) ((μA).prod μN) :=
      (hd.integrable_comp_emb (d).toMeasurableEquiv.measurableEmbedding).mpr (U.integrable_comp hk)
    rw [L2Factorization.canonicalIntegratedAction_apply]
    change U (∫ g, k g ∂(Measure.haar : Measure H)) = ROne (U v)
    calc
      _ = ∫ g, l g ∂(Measure.haar : Measure H) := (U.integral_comp_comm hk).symm
      _ = ∫ p, l (d p) ∂((μA).prod μN) := (hd.integral_comp' (f := (d).toMeasurableEquiv) l).symm
      _ = ∫ n, ∫ a, l (d (a, n)) ∂μA ∂μN := integral_prod_symm _ hprod
      _ = ∫ n, fOne n • π n (U v) ∂μN := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun n => ?_)
        have h (a : A₀) : l (d (a, n)) = f (d (a, n)) • π n (U v) := by
          change U (f (d (a, n)) • R (d (a, n)) v) = _
          rw [map_smul, hRightSplit]
        simp_rw [h]
        exact integral_smul_const _ _
      _ = ROne (U v) := rfl
  have hIntertwine (v : Lp ℂ 2 νC) : U (A v) = B (U v) := by
    simp only [A, B, canonicalTwistedIntegratedAction, ContinuousLinearMap.comp_apply,
      hIntegrated, hTwist]
  have hA : IsTraceClass A := isTraceClass_precomp _ _
    (canonicalCompactTraceExpansion F G hG hcomp f hf hfI).1
  have heqB : (U.comp A).comp V = B := by
    apply ContinuousLinearMap.ext
    intro w
    change U (A (V w)) = B w
    rw [hIntertwine, hUV]
  have heqA : A.comp (V.comp U) = A := by
    apply ContinuousLinearMap.ext
    intro v
    change A (V (U v)) = A v
    rw [hVU]
  obtain ⟨hB, -, hTrace⟩ := operatorTraceCyclicity _ _ A U V hA
  rw [heqB] at hB
  rw [heqB, heqA] at hTrace
  let r := contributingTwistedClasses ΓN θhom (θN).continuous
    (fun x hx => (hR x).mpr hx) fOne fOne.hasCompactSupport
  refine ⟨hA, r, ?_⟩
  rw [← hTrace]
  exact compactTwistedTraceExpansion μN ΓN νN hν θN hR hθν fOne hB

end Twist
end Langlands.TraceFormula
