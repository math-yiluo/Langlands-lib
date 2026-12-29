import Langlands.TraceFormula.GeometricKernel.EllipticFibre
import Langlands.Global.AdelicIntertwiningNormalizedLevi
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.LeftQuotientProduct

/-! # Splitting the full adelic twisted centralizer and its orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel.Adelic

open GroupScheme Global AdelicGroupPoints RestrictionSplitCentre QuotientIntegration

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G) (θ : G ≅ G) (d : AdelicGroupPoints.rationalSubgroup F G)

local notation "A" => AdelicGroupPoints F G
local notation "Z" => canonicalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "τ" => adelicPointsIso F θ
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint d)
local notation "B" => twistedCentralizer (τ) d.val

/-- The subgroup of the positive split centre fixed by the twist. -/
def fixedPositiveCentre : Subgroup (Z) :=
  ((τ).toMulEquiv.toMonoidHom.comp (Z).subtype).eqLocus (Z).subtype

local notation "U" => fixedPositiveCentre θ

theorem mem_fixedPositiveCentre (z : Z) : z ∈ U ↔ τ z.val = z.val := Iff.rfl

theorem isClosed_fixedPositiveCentre : IsClosed (U : Set (Z)) :=
  isClosed_eq ((τ).continuous.comp continuous_subtype_val) continuous_subtype_val

include hG in
/-- Under the positive-centre logarithm the fixed subgroup is the fixed space. -/
theorem mem_fixedPositiveCentre_iff_log (z : Z) : z ∈ U ↔
    realCharacterDualMap F G G θ.hom (characterLog F G z.val) = characterLog F G z.val := by
  let w : Z := ⟨τ z.val,map_mem_canonicalSubgroup θ z.property⟩
  change w.val = z.val ↔ _
  rw [← Subtype.ext_iff, ← (positiveCentreLogEquiv F G hG).injective.eq_iff,
    positiveCentreLogEquiv_apply,positiveCentreLogEquiv_apply,← characterLog_map]
  rfl

/-- The canonical product in terms of the actual central subgroup in the adeles. -/
def adelicCentreProduct : (Z) × (H) ≃ₜ* (A) :=
  let e := (positiveCentreEquiv F G hG).symm
  let f := intrinsicNormOneDecomposition F G hG
  { toMulEquiv := (e.toMulEquiv.prodCongr (MulEquiv.refl _)).trans f.toMulEquiv
    continuous_toFun := f.continuous.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)
    continuous_invFun := ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd).comp
      f.symm.continuous }

local notation "P" => adelicCentreProduct hG

theorem adelicCentreProduct_apply (p : (Z) × (H)) : P p = p.1.val * p.2.val := by
  change intrinsicNormOneDecomposition F G hG ((positiveCentreEquiv F G hG).symm p.1,p.2) = _
  rw [intrinsicNormOneDecomposition_apply,← positiveCentreEquiv_coe F G hG]
  simp only [ContinuousMulEquiv.apply_symm_apply]

theorem measurePreserving_adelicCentreProduct : MeasurePreserving (P)
    ((positiveCentreHaarMeasure F G hG).prod (Measure.haar : Measure (H)))
    (Measure.haar : Measure (A)) := by
  have : SigmaFinite (positiveCentreHaarMeasure F G hG) :=
    (positiveCentreEquiv F G hG).toMeasurableEquiv.sigmaFinite_map
  have he := (measurePreserving_positiveCentreEquiv F G hG).symm
    (positiveCentreEquiv F G hG).toMeasurableEquiv
  exact (measurePreserving_intrinsicNormOneDecomposition F G hG).comp
    (he.prod (MeasurePreserving.id _))

set_option maxHeartbeats 900000 in
/-- In product coordinates the central equation is independent of the rational point. -/
theorem mem_fullCentralizer_product (p : (Z) × (H)) :
    P p ∈ B ↔ p ∈ Subgroup.prod (U) (C) := by
  let w : Z := ⟨τ p.1.val,map_mem_canonicalSubgroup θ p.1.property⟩
  have he : τ (P p) = P (w,normOneTwist θ p.2) := by
    rw [adelicCentreProduct_apply,adelicCentreProduct_apply,map_mul]
    rfl
  have hd : P (1,normOnePoint d) = d.val := by
    rw [adelicCentreProduct_apply,Subgroup.coe_one,one_mul]; rfl
  rw [mem_twistedCentralizer,he,← hd,← map_inv,← map_mul,← map_mul,(P).injective.eq_iff,
    Prod.ext_iff,Subgroup.mem_prod]
  change (p.1⁻¹ * 1 * w = 1 ∧ p.2⁻¹ * normOnePoint d * normOneTwist θ p.2 = normOnePoint d) ↔
    (w.val = p.1.val ∧ _)
  rw [mul_one,inv_mul_eq_one,eq_comm (a := p.1),Subtype.ext_iff]
  rfl

/-- Multiplication identifies the fixed positive centre times the norm-one
centralizer with the full adelic twisted centralizer as topological groups. -/
def fullCentralizerProduct : (U) × (C) ≃ₜ* (B) :=
  (prodSubgroupHomeomorph (U) (C)).symm.trans
    (subgroupContinuousMulEquiv (P) _ _ (mem_fullCentralizer_product hG θ d))

theorem fullCentralizerProduct_apply (p : (U) × (C)) :
    (fullCentralizerProduct hG θ d p).val = p.1.val.val * p.2.val.val :=
  adelicCentreProduct_apply hG (p.1.val,p.2.val)

private def productOrbitMap : LeftQuotient (Subgroup.prod (U) (C)) ≃ₜ LeftQuotient (B) :=
  Homeomorph.Quotient.congr (P).toHomeomorph (by
    intro x y
    rw [QuotientGroup.rightRel_apply,QuotientGroup.rightRel_apply]
    change y * x⁻¹ ∈ Subgroup.prod (U) (C) ↔ P y * (P x)⁻¹ ∈ B
    rw [← map_inv,← map_mul,mem_fullCentralizer_product])

/-- Full twisted orbits have a movable positive central coordinate and a
norm-one orbit coordinate. -/
def fullOrbitProduct : LeftQuotient (U) × LeftQuotient (C) ≃ₜ LeftQuotient (B) :=
  (leftQuotientProdHomeomorph (U) (C)).symm.trans (productOrbitMap hG θ d)

theorem fullOrbitProduct_mk (z : Z) (x : H) :
    fullOrbitProduct hG θ d (Quotient.mk _ z,Quotient.mk _ x) = Quotient.mk _ (z.val * x.val) := by
  change productOrbitMap hG θ d ((leftQuotientProdHomeomorph (U) (C)).symm
    (Quotient.mk _ (z,x).1,Quotient.mk _ (z,x).2)) = _
  rw [← leftQuotientProdHomeomorph_mk (U) (C) (z,x),Homeomorph.symm_apply_apply,
    ← adelicCentreProduct_apply hG (z,x)]
  rfl

end Langlands.TraceFormula.GeometricKernel.Adelic
