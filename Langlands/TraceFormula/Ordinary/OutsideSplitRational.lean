import Langlands.TraceFormula.Ordinary.OutsideAugmentation
import Langlands.TraceFormula.Ordinary.OutsideSplitHeight
import Langlands.Global.AdelicCentralPositiveHeightProof
import Langlands.Global.RationalIdeleSignExtension

/-! # A single possible radius for the rational split torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

/-- Removing the positive central factor leaves all finite components unchanged. -/
theorem finite_projection {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) (g : AdelicGroupPoints F G) :
    finite F G (canonicalNormOneProjection hG g).val = finite F G g := by
  let e := intrinsicNormOneDecomposition F G hG
  obtain ⟨p, rfl⟩ := e.surjective g
  change finite F G (e.symm (e p)).2.val = finite F G (e p)
  rw [e.symm_apply_apply, show e p = _ from intrinsicNormOneDecomposition_apply F G hG p,
    map_mul, RepresentationGrowth.finite_positivePointMap F _ _
      (isSplitComponent_canonicalComponent F G).1.1.1, one_mul]

namespace SplitDual
open RationalIdeleSign
local notation "T" => group ℚ
local notation "A" => AdelicGroupPoints ℚ T
local notation "B" => InfiniteAdelicGroupPoints ℚ T
local notation "N" => normOneSubgroup ℚ T
local notation "pr" => canonicalNormOneProjection (reductive ℚ)

private theorem real_value (u : ℝˣ) :
    ((IdeleAbsoluteValue.full ℚ (realInclusion u) : ℝ≥0) : ℝ) = |(u : ℝ)| := by
  classical
  change ((IdeleAbsoluteValue.full ℚ (infiniteIdelesInclusion ℚ
    (Units.map (PositiveRealIdeles.infiniteRealEmbedding ℚ).toMonoidHom u)) : ℝ≥0) : ℝ) = _
  rw [IdeleAbsoluteValue.full_infiniteIdelesInclusion, IdeleAbsoluteValue.coe_infinite,
    Fintype.prod_subsingleton _ Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one, pow_one]
  exact PositiveRealIdeles.norm_realEmbedding ℚ Rat.infinitePlace u.val

private theorem finite_value (g : A) (hg : finite ℚ T g = 1) :
    finiteProjection (adelicCoordinate ℚ g) = 1 := by
  have he : splitTorus.affineUnitsEquiv Unit (CommRingCat.of ℚ) (CommAlgCat.of ℚ (FiniteAdeles ℚ))
      (finite ℚ T g) () = finiteProjection (adelicCoordinate ℚ g) :=
    congrFun (splitTorus.algebraPointsEquiv_naturality (R := CommRingCat.of ℚ) Unit
      (AlgHom.snd ℚ (InfiniteAdeles ℚ) (FiniteAdeles ℚ)) g) ()
  rw [← he, hg, map_one]
  rfl

theorem rational_norm_one (y : N) (hf : finite ℚ T y.val = 1)
    (hp : 0 < (realProjection (adelicCoordinate ℚ y.val) : ℝ)) : y = 1 := by
  have h := realInclusion_mul_finiteInclusion (adelicCoordinate ℚ y.val)
  rw [finite_value _ hf, map_one, mul_one] at h
  have hl := heightChart_log ℚ y.val
  rw [(characterLog_eq_zero_iff ℚ T y.val).mpr y.property, map_zero] at hl
  have he := congrArg Real.exp hl.symm
  rw [Real.exp_log (IdeleAbsoluteValue.full_pos _ _), Real.exp_zero] at he
  have hu : realProjection (adelicCoordinate ℚ y.val) = 1 := by
    apply Units.ext
    rw [← abs_of_pos hp, ← real_value, h]
    exact he
  rw [hu, map_one] at h
  apply Subtype.ext
  apply (adelicCoordinate ℚ).injective
  change adelicCoordinate ℚ y.val = adelicCoordinate ℚ 1
  rw [map_one, h.symm]

theorem rational_projection : ∀ᶠ g in 𝓝 (1 : B), pr (ofInfinite ℚ T g) = 1 := by
  have hc : Continuous (fun g : A => pr g) :=
    continuous_snd.comp (intrinsicNormOneDecomposition ℚ T (reductive ℚ)).symm.continuous
  have hr : Continuous (fun g : B =>
      (realProjection (adelicCoordinate ℚ (pr (ofInfinite ℚ T g)).val) : ℝ)) :=
    Units.continuous_val.comp (realProjection.continuous.comp ((adelicCoordinate ℚ).continuous.comp
      (continuous_subtype_val.comp (hc.comp (ofInfinite ℚ T).continuous))))
  filter_upwards [(hr.continuousAt (x := 1)).eventually (lt_mem_nhds (a := (0 : ℝ))
    (by simp only [map_one, Subgroup.coe_one, Units.val_one, zero_lt_one]))] with g hg
  exact rational_norm_one _ (by rw [finite_projection, finite_ofInfinite]) hg

universe w
variable (D : DiscreteComponent.{w} ℚ T)

/-- Radius of the infinitesimal character of the trivial representation in the chosen frame. -/
def rationalRadius : ℝ :=
  infinitesimalRadius ℚ T D.data.induction.hsmooth D.data.frame
    (trivialInfinitesimal D.data.induction.hsmooth)

theorem radius_eq_rationalRadius {t : ℝ} (π : D.support t) : t = rationalRadius D :=
  radius_of_projection (reductive ℚ) D.data.induction.hsmooth rational_projection D.data.frame
    (π := π.val) π.property.1.1

end SplitDual
end Langlands.TraceFormula.Ordinary.OutsideRatios
