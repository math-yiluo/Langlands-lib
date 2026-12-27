import Langlands.Stabilization.TwistedElliptic.TransporterInputs
import Langlands.Stabilization.TwistedElliptic.CriterionStableLift
import Langlands.GroupScheme.Derived.CentralKernelCancellation
import Langlands.GroupScheme.LocalGroupIsoBaseChangeNaturality
import Langlands.GroupScheme.IntegralModel

/-! # Reflection of centralizers on the two simply connected covers -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

namespace Enlargement

variable {F : Type u} [Field F] {C H D : GroupScheme (Spec (CommRingCat.of F))}
  {π : H ⟶ D} {U : Over (Spec (CommRingCat.of F))}

set_option backward.isDefEq.respectTransparency false in
private theorem commute_lift_affine [IsAffineHom U.hom] (hC : IsSemisimple C)
    (hπ : IsCentralIsogeny π) (a : C ⟶ H) (x : U ⟶ H.X)
    (hx : ∀ (V : Over (Spec (CommRingCat.of F))) (f : V ⟶ U) (y : V ⟶ C.X),
      Commute ((f ≫ x) ≫ π.hom.hom) ((y ≫ a.hom.hom) ≫ π.hom.hom)) (y : U ⟶ C.X) :
    Commute x (y ≫ a.hom.hom) := by
  let b := U.hom
  let H' := (GroupScheme.baseChange b).obj H
  let a' := (GroupScheme.baseChange b).map a
  let x' := (baseChangeBasePointsEquiv b H).symm x
  have := (hπ.baseChange b).kernel_isFinite
  have he : a' ≫ (H'.innerIso x').hom = a' := by
    apply hC.centralKernel_cancel_baseChange π hπ.isCentral_kernelι b
    refine hom_ext_points fun T t => ?_
    rw [Grp.comp_hom_hom, Grp.comp_hom_hom, Grp.comp_hom_hom,
      ← Category.assoc, ← Category.assoc, ← Category.assoc,
      comp_innerIso_hom]
    apply (baseChangePointsEquiv b D T).injective
    simp only [baseChangePointsEquiv_comp, map_mul, map_inv, MonObj.mul_comp, GrpObj.inv_comp,
      a', b, LocalGroupIso.baseChangePointsEquiv_constantSection, x',
      MulEquiv.apply_symm_apply]
    rw [(hx _ (LocalGroupIso.baseChangeTestPoint T) (baseChangePointsEquiv b C T t)).eq,
      mul_inv_cancel_right]
  let y' := (baseChangeBasePointsEquiv b C).symm y
  have h := congrArg (fun f : (GroupScheme.baseChange b).obj C ⟶ H' => y' ≫ f.hom.hom) he
  change y' ≫ (a' ≫ (H'.innerIso x').hom).hom.hom = y' ≫ a'.hom.hom at h
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self,
    mul_inv_eq_iff_eq_mul] at h
  have hc := congrArg (baseChangeBasePointsEquiv b H) h
  unfold Commute SemiconjBy
  simpa only [a', y', x', map_mul, baseChangeBasePointsEquiv_comp,
    MulEquiv.apply_symm_apply] using hc

/-- Commutation with a semisimple image can be checked after a central
isogeny followed by a monomorphism. -/
theorem commute_lift_of_semisimple {J : GroupScheme (Spec (CommRingCat.of F))}
    (hC : IsSemisimple C) (hπ : IsCentralIsogeny π) (a : C ⟶ H)
    (j : D ⟶ J) [Mono j.hom.hom] (x : U ⟶ H.X)
    (hx : ∀ (V : Over (Spec (CommRingCat.of F))) (f : V ⟶ U) (y : V ⟶ C.X),
      Commute (f ≫ x ≫ (π ≫ j).hom.hom) ((y ≫ a.hom.hom) ≫ (π ≫ j).hom.hom))
    (V : Over (Spec (CommRingCat.of F))) (f : V ⟶ U) (y : V ⟶ C.X) :
    Commute (f ≫ x) (y ≫ a.hom.hom) := by
  unfold Commute SemiconjBy
  apply Over.OverMorphism.ext
  refine Scheme.Cover.hom_ext V.left.affineOpenCover.openCover _ _ fun i => ?_
  let W := Over.mk (V.left.affineOpenCover.f i ≫ V.hom)
  let r : W ⟶ V := Over.homMk (V.left.affineOpenCover.f i) rfl
  have : IsAffine W.left := (inferInstance : IsAffine (Spec (V.left.affineOpenCover.X i)))
  have : IsAffineHom W.hom := inferInstance
  have hh : Commute (r ≫ f ≫ x) ((r ≫ y) ≫ a.hom.hom) := by
    apply commute_lift_affine hC hπ a
    intro T p t
    unfold Commute SemiconjBy
    apply (cancel_mono j.hom.hom).mp
    simpa only [Grp.comp_hom_hom, MonObj.mul_comp, Category.assoc] using
      (hx T (p ≫ r ≫ f) t).eq
  have he : r ≫ ((f ≫ x) * (y ≫ a.hom.hom)) = r ≫ ((y ≫ a.hom.hom) * (f ≫ x)) := by
    simpa only [MonObj.comp_mul, Category.assoc] using hh.eq
  exact congrArg CommaMorphism.left he

end Enlargement

/-- Reflection of the three centralizer conditions needed to compare
the two lifted conjugations of a transporter. -/
theorem enlargementCoverKernel : EnlargementCoverKernelStatement.{u} := by
  intro F _ _ L q M R P W
  have hI := R.coverI.isSimplyConnectedCover
  have hG := R.coverG.isSimplyConnectedCover
  have : Mono R.dI.hom.hom := R.coverI.isDerivedSubgroup.isRepresentedBy.1
  have : Mono R.dG.hom.hom := R.coverG.isDerivedSubgroup.isRepresentedBy.1
  have : Mono (identityComponentι M.I).hom.hom := Over.mono_of_mono_left _
  have : Mono M.i.hom.hom := M.closed.mono_overHom
  have : Mono P.j.hom.hom := P.closedJ.mono_overHom
  let d := R.dI ≫ identityComponentι M.I ≫ M.i ≫ P.j
  have : Mono d.hom.hom := by simp only [d, Grp.comp_hom_hom]; infer_instance
  have : Mono (R.dG ≫ P.j).hom.hom := by rw [Grp.comp_hom_hom]; infer_instance
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    apply mem_center.mpr
    intro V f y
    have hc := Enlargement.commute_lift_of_semisimple hI.isSimplyConnected.isSemisimple
      hI.isCentralIsogeny (𝟙 R.CI) d g (fun T p t => by
        have h := hg T p _ (P.stableCover_mem t)
        rw [P.stableCover_factor] at h
        simpa only [Grp.id_hom_hom, Category.comp_id] using h) V f y
    simpa only [Grp.id_hom_hom, Category.comp_id] using hc
  · intro g hg
    apply mem_center.mpr
    intro V f y
    have hc := Enlargement.commute_lift_of_semisimple hG.isSimplyConnected.isSemisimple
      hG.isCentralIsogeny (𝟙 R.CG) (R.dG ≫ P.j) g
      (fun T p _ => mem_center.mp hg T p _) V f y
    simpa only [Grp.id_hom_hom, Category.comp_id] using hc
  · intro g hg V f y hy
    obtain ⟨t, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    refine Enlargement.commute_lift_of_semisimple hI.isSimplyConnected.isSemisimple
      hG.isCentralIsogeny R.lift (R.dG ≫ P.j) g ?_ V f t
    intro T p u
    have h := hg T p _ (P.stableCover_mem u)
    rw [Enlargement.stableCover, Grp.comp_hom_hom, ← Category.assoc u] at h
    exact h

end Langlands.Stabilization.TwistedElliptic
