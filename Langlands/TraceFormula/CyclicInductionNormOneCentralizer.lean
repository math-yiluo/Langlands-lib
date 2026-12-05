import Langlands.TraceFormula.CyclicInductionCharacter
import Langlands.TraceFormula.GeneralLinearBaseChangeNormPairing
import Langlands.Global.IdeleNormAbsoluteValue
import Langlands.BaseChange.CyclicInductionCentralizer

/-!
# Norm-one centralizers and rational points for cyclic induction

Restriction of scalars preserves the idele absolute value of the determinant. At a rational
pair with regular semisimple induced matrix, the isomorphism of full adelic centralizers
therefore restricts to the norm-one centralizers. It identifies their rational points by the
restriction-of-scalars isomorphism of the centralizers over the fields.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme Langlands.BaseChange
open Langlands.QuotientIntegration Langlands.JacquetLanglands

namespace Langlands.TraceFormula

attribute [local instance] generalLinearInductionMatchingIsAffine generalLinearInductionMatchingSmooth

set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency.types false

/-- The centralizer in a subgroup is the restriction of the ambient centralizer. -/
def subgroupCentralizerEquiv {G : Type*} [Group G] [TopologicalSpace G]
    (N : Subgroup G) (r : N) :
    twistedCentralizer (MonoidHom.id N) r ≃ₜ*
      N.subgroupOf (twistedCentralizer (MonoidHom.id G) r.val) where
  toFun c := ⟨⟨c.val, (mem_twistedCentralizer_id_iff _ _).mpr
    (congrArg Subtype.val ((mem_twistedCentralizer_id_iff _ _).mp c.property))⟩, c.val.property⟩
  invFun c := ⟨⟨c.val.val, c.property⟩, (mem_twistedCentralizer_id_iff _ _).mpr
    (Subtype.ext ((mem_twistedCentralizer_id_iff _ _).mp c.val.property))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    |>.subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    |>.subtype_mk _

set_option hygiene false in
local notation "Hₘ" => GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of L)
set_option hygiene false in
local notation "Gₘₗ" => GroupScheme.GeneralLinear.groupScheme (Fin (m * l)) (CommRingCat.of K)
set_option hygiene false in
local notation "NH" => normOneSubgroup L Hₘ
set_option hygiene false in
local notation "NG" => normOneSubgroup K Gₘₗ
set_option hygiene false in
local notation "CH" => twistedCentralizer (MonoidHom.id NH) r
set_option hygiene false in
local notation "CG" => twistedCentralizer (MonoidHom.id NG) q

variable {K : Type u} [Field K] [NumberField K] {L : Type u} [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] {l : ℕ} (b : Module.Basis (Fin l) K L) {m : ℕ}

/-- The image under adelic induction has norm one exactly when the original point does. -/
theorem adelicInduction_mem_normOne_iff (a : AdelicGroupPoints L Hₘ) :
    adelicInduction K L b m a ∈ NG ↔ a ∈ NH := by
  rw [GeneralLinearGroupPoints.mem_normOneSubgroup_iff_determinantNorm,
    GeneralLinearGroupPoints.mem_normOneSubgroup_iff_determinantNorm,
    adelicHomeomorph_adelicInduction]
  let g := GeneralLinearGroupPoints.adelicHomeomorph L m a
  change IdeleAbsoluteValue.full K (AdelicGL.determinant K (m * l)
      (adelicRestriction K L b m g)) = 1 ↔
    IdeleAbsoluteValue.full L (AdelicGL.determinant L m g) = 1
  rw [det_adelicRestriction, AdelicFunctoriality.full_ideleNorm]

variable (r' : GL (Fin m) L) (hr : IsRegularSemisimple (restrictionEmbedding b m r'))
  (r : NH) (q : NG)
  (hr' : GeneralLinearGroupPoints.adelicHomeomorph L m r.val = AdelicGL.rational L m r')
  (hq : GeneralLinearGroupPoints.adelicHomeomorph K (m * l) q.val =
    AdelicGL.rational K (m * l) (restrictionEmbedding b m r'))

/-- The adelic centralizer isomorphism restricted to the norm-one centralizers. -/
def inductionNormOneCentralizerEquiv : CH ≃ₜ* CG :=
  let E := adelicInductionCentralizerEquiv r' hr r.val q.val hr' hq
  (subgroupCentralizerEquiv NH r).trans
    ((subgroupContinuousMulEquiv E _ _ fun c => by
      change (E c).val ∈ NG ↔ c.val ∈ NH
      rw [adelicInductionCentralizerEquiv_apply]
      exact adelicInduction_mem_normOne_iff b c.val).trans (subgroupCentralizerEquiv NG q).symm)

theorem inductionNormOneCentralizerEquiv_apply (c : CH) :
    (inductionNormOneCentralizerEquiv b r' hr r q hr' hq c).val.val =
      adelicInduction K L b m c.val.val :=
  adelicInductionCentralizerEquiv_apply r' hr r.val q.val hr' hq (subgroupCentralizerEquiv NH r c).val

set_option maxHeartbeats 1500000 in
/-- The identification of norm-one centralizers carries rational points to rational points in
both directions. -/
theorem inductionNormOneCentralizerEquiv_mem_rational_iff (c : CH) :
    (inductionNormOneCentralizerEquiv b r' hr r q hr' hq c).val ∈ rationalNormOneSubgroup K Gₘₗ ↔
      c.val ∈ rationalNormOneSubgroup L Hₘ := by
  let P := GeneralLinearGroupPoints.adelicHomeomorph L m
  let Q := GeneralLinearGroupPoints.adelicHomeomorph K (m * l)
  let e := inductionNormOneCentralizerEquiv b r' hr r q hr' hq
  rw [mem_rationalNormOneSubgroup_gl_iff, mem_rationalNormOneSubgroup_gl_iff]
  change Q (e c).val.val ∈ (AdelicGL.rational K (m * l)).range ↔
    P c.val.val ∈ (AdelicGL.rational L m).range
  rw [inductionNormOneCentralizerEquiv_apply, adelicHomeomorph_adelicInduction]
  constructor
  · rintro ⟨d, hd⟩
    have hc : (e c).val ∈ CG := (e c).property
    rw [mem_twistedCentralizer_id_iff] at hc
    have hc' := congrArg (fun z : NG => Q z.val) hc
    change Q ((e c).val.val * q.val) = Q (q.val * (e c).val.val) at hc'
    rw [map_mul, map_mul, hq] at hc'
    have hdc : Q (e c).val.val = AdelicGL.rational K (m * l) d := by
      rw [inductionNormOneCentralizerEquiv_apply, adelicHomeomorph_adelicInduction]
      exact hd.symm
    rw [hdc, ← map_mul, ← map_mul] at hc'
    have hd' : d ∈ glCentralizer (restrictionEmbedding b m r') :=
      (mem_twistedCentralizer_id_iff _ _).mpr (AdelicGL.rational_injective K (m * l) hc')
    rw [← glCentralizer_map_restrictionEmbedding b r' hr] at hd'
    obtain ⟨x, _, rfl⟩ := hd'
    refine ⟨x, adelicRestriction_injective K L b m ?_⟩
    rw [adelicRestriction_rational]
    exact hd
  · rintro ⟨d, hd⟩
    exact ⟨restrictionEmbedding b m d, (adelicRestriction_rational K L b m d).symm.trans
      (congrArg (adelicRestriction K L b m) hd)⟩

end Langlands.TraceFormula
