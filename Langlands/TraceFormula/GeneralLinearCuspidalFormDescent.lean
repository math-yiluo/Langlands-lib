import Langlands.TraceFormula.CyclicAdelicTests
import Langlands.Global.Factors.CuspidalSplitCentreUnitaryProof
import Langlands.Automorphic.GroupSchemeQuotientL2
import Langlands.Global.PositiveRealTorusIntrinsic
import Langlands.GroupScheme.Rational.Characters
import Langlands.Global.AdelicGroupPointTopology
import Langlands.GroupScheme.Rational.GeneralLinearCharacterAdapters

/-! # Descent of split-centre-trivial cusp forms of `GL_n` to the positive quotient

A cuspidal operator realization of `GL_{r+1}` over a number field that is trivial on the split
centre (`IsTrivialOnSplitCentre`) has each of its continuous forms invariant under the positive
real scalar matrices and the rational points, so each form is the pullback of a continuous
function on the positive rational quotient of the scheme group `GL_{r+1}` for its central
torus `G_m`. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.CuspidalPairPoles
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.TraceFormula

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 440000

private local instance formDescentBaseAffine (K : Type u) [Field K] (n : ℕ) :
    IsAffine (cyclicBaseGroup K n).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance formDescentBaseSmooth (K : Type u) [Field K] (n : ℕ) :
    Smooth (cyclicBaseGroup K n).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
private local instance formDescentContinuousGroup (F : Type u) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _

section Descent

variable (F : Type u) [Field F] [NumberField F] (r : ℕ)

set_option hygiene false in
local notation "G" => cyclicBaseGroup F (r + 1)
set_option hygiene false in
local notation "R₀" => CommRingCat.of F
set_option hygiene false in
local notation "A₀" => CommAlgCat.of F (Adeles F)
set_option hygiene false in
local notation "Z" => Gm (Spec R₀)
set_option hygiene false in
local notation "z" => GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) R₀
set_option hygiene false in
local notation "d" => GeneralLinearGroupPoints.adelicHomeomorph F (r + 1)
set_option hygiene false in
local notation "Γ" => positiveRationalSubgroup F G Z z

private theorem characterValue_id_gm (x : AdelicGroupPoints F (Z).toGrp) :
    Lie.characterValue (𝟙 Z) x = Gm.affineUnitsEquiv R₀ A₀ x := by
  change Gm.affineUnitsEquiv R₀ A₀ (x ≫ (CommGroupScheme.groupHom (𝟙 Z)).hom.hom) = _
  change Gm.affineUnitsEquiv R₀ A₀ (x ≫ 𝟙 _) = _
  rw [Category.comp_id]

private theorem adelicHomeomorph_scalarTorus (x : AdelicGroupPoints F (Z).toGrp) :
    d (PositiveRealTorus.pointMap F (Z).toGrp G (Adeles F) z x) =
      AdelicGL.scalar F (r + 1) (Gm.affineUnitsEquiv R₀ A₀ x) := by
  let X := (algSpec R₀).obj (Opposite.op A₀)
  let e := (GroupScheme.Corepresented.affineSectionsAlgEquiv (R := R₀) A₀).symm
  change GroupScheme.GeneralLinear.affinePointsEquiv (Fin (r + 1)) R₀ A₀ (x ≫ (z).hom.hom) =
    Matrix.GeneralLinearGroup.scalar (Fin (r + 1)) (Gm.affineUnitsEquiv R₀ A₀ x)
  have h := GroupScheme.GeneralLinear.pointsEquiv_scalarTorus
    (n := Fin (r + 1)) (R := R₀) X x
  rw [GroupScheme.GeneralLinear.pointsEquiv_eq_affinePointsEquiv,
    GroupScheme.GeneralLinear.gm_pointsEquiv_eq_affinePointsEquiv] at h
  have hs := Matrix.GeneralLinearGroup.map_scalar (n := Fin (r + 1))
    (GroupScheme.Corepresented.affineSectionsIso (R := R₀) A₀).inv.hom.toRingHom
    (Gm.affineUnitsEquiv R₀ A₀ x)
  apply Units.ext
  ext a b
  apply e.injective
  exact congrArg (fun m : Matrix.GeneralLinearGroup (Fin (r + 1)) ((algΓ R₀).obj X).unop =>
    m.val a b) (h.trans hs.symm)

variable [CompactSpace (AdeleQuotient F)] (R : CuspidalOperatorRealization F r)

/-- Triviality on the positive real scalar matrices makes each continuous
cuspidal form descend to the positive rational quotient of the scheme group. -/
theorem generalLinearCuspidalForm_descends_of_splitCentre
    (hR : IsTrivialOnSplitCentre R) (f : R.Space) :
    ∃ h : C(PositiveRationalQuotient F G Z z, ℂ),
      continuousGeneralLinearEquiv F (r + 1) (positiveQuotientContinuousPullback F G Z z h) =
        R.realization.toContinuous f := by
  let b := R.realization.toContinuous f
  let ev : AdelicGroupPoints F G → ℂ := ContinuousRationalFunctions.evaluate F (r + 1) b ∘ d
  let H : Subgroup (AdelicGroupPoints F G) :=
    { carrier := {a | ∀ x, ev (a * x) = ev x}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb x
        change ev ((a * b) * x) = ev x
        rw [mul_assoc, ha (b * x), hb x]
      inv_mem' := by
        intro a ha x
        have h := ha (a⁻¹ * x)
        rwa [← mul_assoc, mul_inv_cancel, one_mul, eq_comm] at h }
  have hpos : imageSubgroup F Z G z ≤ H := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨t, ht⟩ := (mem_intrinsicSubgroup_iff F Z a).mp ha (𝟙 Z)
    rw [characterValue_id_gm] at ht
    intro x
    change ContinuousRationalFunctions.evaluate F (r + 1) b (d (_ * x)) = _
    rw [map_mul, adelicHomeomorph_scalarTorus, ← ht]
    exact hR _ (isPositiveArchimedeanScalar_positiveRealIdeles t) f (d x)
  have hrat : rationalSubgroup F G ≤ H := by
    rintro _ ⟨a, rfl⟩ x
    change ContinuousRationalFunctions.evaluate F (r + 1) b (d (_ * x)) = _
    rw [map_mul, GeneralLinearGroupPoints.adelicHomeomorph_rational]
    exact ContinuousRationalFunctions.evaluate_rational F (r + 1) b _ (d x)
  have hinv : ∀ (a : Γ) (x : AdelicGroupPoints F G), ev (a.val * x) = ev x :=
    fun a => sup_le hpos hrat a.2
  have hcont : Continuous ev :=
    (ContinuousRationalFunctions.continuous_evaluate F (r + 1) b).comp (d).continuous
  let h : C(PositiveRationalQuotient F G Z z, ℂ) :=
    ⟨LeftCosetSpace.lift Γ ev hinv, LeftCosetSpace.continuous_lift Γ ev hinv hcont⟩
  refine ⟨h, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change ev ((d).symm x) = ContinuousRationalFunctions.evaluate F (r + 1) b x
  simp only [ev, Function.comp_apply, ContinuousMulEquiv.apply_symm_apply]

end Descent

end Langlands.TraceFormula
