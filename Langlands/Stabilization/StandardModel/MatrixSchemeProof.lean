import Langlands.Stabilization.StandardModel.MatrixClosureReductive
import Langlands.Stabilization.StandardModel.MatrixChartCharacters
import Langlands.Stabilization.StandardModel.MatrixTorusChart
import Langlands.GroupScheme.Absolute.RationalNormalizer

/-! # The closure scheme and its charted matrix tori -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Coefficient MatrixClosure
local notation "RC" => CommRingCat.of ℂ
variable {n : ℕ} {H T : Subgroup (ComplexGL n)}

set_option backward.isDefEq.respectTransparency false

namespace MatrixChart

theorem lift (ha : Algebraic H) (c : TorusChart T) (hle : T ≤ H) :
    ∃ (S : CommGroupScheme (Spec RC)) (i : S.toGrp ⟶ scheme H),
      IsSplitTorus S.toGrp ∧ IsClosedSubgroup i ∧
      ((∀ U, T ≤ U → U ≤ H → Nonempty (TorusChart U) → U = T) → IsMaximalTorus i) ∧
      ∀ x : rationalPoints (scheme H),
        x ∈ (SubgroupFunctor.range i).carrier base ↔ (rep H).rationalMatrix x ∈ T := by
  by_cases hm : ∀ U, T ≤ U → U ≤ H → Nonempty (TorusChart U) → U = T
  · obtain ⟨S,i,hi,hp⟩ := exists_isMaximalTorus ha
      (isMaximalMatrixTorus_iff_chart.mpr ⟨⟨c⟩,hle,hm⟩)
    exact ⟨S,i,IsTorus.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting hi.1,
      hi.2.1, fun _ => hi, hp⟩
  obtain ⟨I,hI,⟨e⟩⟩ := isSplitTorus_scheme c.isMatrixTorus
  have := (isClosedSubgroup_incl H).mono_overHom
  have := (isClosedSubgroup_incl T).mono_overHom
  obtain ⟨j,hj⟩ := SubgroupFunctor.exists_factor_of_range_le (range_incl_mono hle)
  let S := splitTorus.commGroupScheme (Spec RC) I
  let i : S.toGrp ⟶ scheme H := e.inv ≫ j
  have hcomp : i.hom.hom ≫ (incl H).hom.hom = e.inv.hom.hom ≫ (incl T).hom.hom := by
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom]
    simp only [i,Category.assoc,hj]
  have he : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom,e.hom_inv_id]
    rfl
  have : IsIso e.inv.hom.hom := ⟨⟨e.hom.hom.hom,by
    rw [← Grp.comp_hom_hom,e.inv_hom_id]
    rfl,he⟩⟩
  have : Mono (i.hom.hom ≫ (incl H).hom.hom) := by rw [hcomp]; infer_instance
  have : Mono i.hom.hom := mono_of_mono i.hom.hom (incl H).hom.hom
  have hS : IsSplitTorus S.toGrp := isSplitTorus_splitTorus I
  have : IsAffineHom S.toGrp.X.hom := hS.isAffineHom
  refine ⟨S,i,hS,hS.isTorus.isClosedSubgroup_of_mono i,fun h => (hm h).elim,fun x => ?_⟩
  change x ∈ _ ↔ ratMat n (x ≫ (incl H).hom.hom) ∈ T
  rw [SubgroupFunctor.mem_range, ← closure_eq_of_algebraic c.closed,
    ← mem_range_incl_iff, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y ≫ e.inv.hom.hom,by rw [Category.assoc,Category.assoc,hcomp]⟩
  · rintro ⟨y,hy⟩
    refine ⟨y ≫ e.hom.hom.hom, ?_⟩
    apply (cancel_mono (incl H).hom.hom).mp
    rw [Category.assoc, hcomp, Category.assoc, reassoc_of% he, hy]

variable {S : CommGroupScheme (Spec RC)} {i : S.toGrp ⟶ scheme H}

set_option maxHeartbeats 500000 in
theorem conjugation (ha : Algebraic H) (hle : T ≤ H)
    (hS : IsSplitTorus S.toGrp) (hi : IsClosedSubgroup i)
    (hp : ∀ x : rationalPoints (scheme H),
      x ∈ (SubgroupFunctor.range i).carrier base ↔ (rep H).rationalMatrix x ∈ T)
    (x : rationalPoints (scheme H)) :
    (x ∈ normalizerPoints i ↔ (rep H).rationalMatrix x ∈ Subgroup.normalizer (T : Set _)) ∧
    (x ∈ centralizerPoints i ↔ (rep H).rationalMatrix x ∈ Subgroup.centralizer (T : Set _)) := by
  have := hS.smooth
  have : IsReduced S.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ S.toGrp.X.hom
  have : IsClosedImmersion i.hom.hom.left := hi
  have := (isClosedSubgroup_incl H).mono_overHom
  have hn : normalizerPoints i =
      Subgroup.normalizer ((SubgroupFunctor.range i).carrier base : Set (rationalPoints (scheme H))) :=
    (torusNormalizer_carrier_base i).symm.trans
      (SubgroupFunctor.normalizer_range_carrier_base_eq_algClosed_points hi)
  constructor
  · rw [hn,Subgroup.mem_normalizer_iff,Subgroup.mem_normalizer_iff]
    constructor
    · intro h y
      by_cases hy : y ∈ H
      · obtain ⟨z,rfl⟩ := exists_pointMap_eq ha hy
        change (rep H).rationalMatrix z ∈ T ↔ _ * (rep H).rationalMatrix z * _ ∈ T
        rw [← map_inv,← map_mul,← map_mul,← hp,← hp]
        exact h z
      · exact (iff_of_false (fun h => hy (hle h)) fun h => hy (by
          have hh := H.mul_mem (H.mul_mem (H.inv_mem (pointMap_mem ha x)) (hle h))
            (pointMap_mem ha x)
          change (pointMap H x)⁻¹ * (pointMap H x * y * (pointMap H x)⁻¹) * pointMap H x ∈ H at hh
          simpa [mul_assoc] using hh))
    · intro h y
      rw [hp,hp,map_mul,map_mul,map_inv]
      exact h _
  · rw [mem_centralizerPoints,Subgroup.mem_centralizer_iff]
    constructor
    · intro h y hy
      obtain ⟨z,rfl⟩ := exists_pointMap_eq ha (hle hy)
      obtain ⟨t,rfl⟩ := SubgroupFunctor.mem_range.mp ((hp z).mpr hy)
      have ht : t ≫ (i ≫ ((scheme H).innerIso x).hom).hom.hom = t ≫ i.hom.hom := by rw [h]
      rw [Grp.comp_hom_hom,← Category.assoc,comp_innerIso_hom,constantPoint_self] at ht
      have he := congrArg (rep H).rationalMatrix (mul_inv_eq_iff_eq_mul.mp ht)
      rw [map_mul,map_mul] at he
      exact he.symm
    · intro h
      apply hom_ext_of_basePoints
      intro t
      rw [Grp.comp_hom_hom,← Category.assoc,comp_innerIso_hom,constantPoint_self]
      apply (rep H).rationalMatrix_injective
      rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul]
      exact (h _ ((hp _).mp (SubgroupFunctor.mem_range.mpr ⟨t,rfl⟩))).symm

theorem points (ha : Algebraic H) (hle : T ≤ H) (hi : IsClosedSubgroup i)
    (hp : ∀ x : rationalPoints (scheme H),
      x ∈ (SubgroupFunctor.range i).carrier base ↔ (rep H).rationalMatrix x ∈ T)
    (c : TorusChart T) :
    ∃ e : (Fin c.rank → ℂˣ) ≃* rationalPoints S.toGrp,
      ∀ z, (rep H).rationalMatrix (rationalPoints.map i (e z)) = (c.coord z).val := by
  have := hi.mono_overHom
  have := (isClosedSubgroup_incl H).mono_overHom
  let f := (rep H).rationalMatrix.comp (rationalPoints.map i)
  let g : rationalPoints S.toGrp →* T := f.codRestrict T fun t =>
    (hp _).mp (SubgroupFunctor.mem_range.mpr ⟨t,rfl⟩)
  have hg : Function.Bijective g := by
    constructor
    · intro t u h
      apply (cancel_mono i.hom.hom).mp
      exact (rep H).rationalMatrix_injective (congrArg Subtype.val h)
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := exists_pointMap_eq ha (hle hy)
      obtain ⟨t,rfl⟩ := SubgroupFunctor.mem_range.mp ((hp z).mpr hy)
      exact ⟨t,rfl⟩
  let E := MulEquiv.ofBijective g hg
  exact ⟨c.coord.trans E.symm,fun z => congrArg Subtype.val (E.apply_symm_apply (c.coord z))⟩

end MatrixChart

theorem matrixScheme : MatrixSchemeStatement := by
  intro n H hH hc
  refine ⟨scheme H,rep H,reductive hH hc,isClosedSubgroup_incl H,rep_range hH.1,?_⟩
  intro T c hle
  obtain ⟨S,i,hS,hi,hm,hp⟩ := MatrixChart.lift hH.1 c hle
  refine ⟨S,i,hS,hi,hm,MatrixChart.conjugation hH.1 hle hS hi hp,?_⟩
  obtain ⟨e,he⟩ := MatrixChart.points hH.1 hle hi hp c
  have hcl : IsClosedSubgroup ((rep H).restrict i) := by
    have : IsClosedImmersion i.hom.hom.left := hi
    have : IsClosedImmersion (rep H).hom.hom.left := isClosedSubgroup_incl H
    change IsClosedImmersion (i.hom.hom.left ≫ (rep H).hom.hom.left)
    infer_instance
  obtain ⟨X,hX⟩ := MatrixChart.lattice ((rep H).restrict i) hcl hS c e
    (fun z => (MatrixRepresentation.rationalMatrix_restrict _ _ _).trans (he z))
  exact ⟨e,X,he,hX⟩

end Langlands.Stabilization.StandardModel
