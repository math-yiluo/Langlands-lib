import Langlands.Stabilization.TwistedElliptic.OrbitalNeutralComparison
import Langlands.GroupScheme.Torus.StrictHenselianMaximalReduction

/-! # Fixed groups of twisted sections over arbitrary test schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.SpecialEndpoint

open GroupScheme Endoscopy.SimultaneousTransfer

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} {G : GroupScheme S} (θ : G ≅ G)
  {U V : Over S}

/-- The twisted adjoint action over the scheme of definition of a section. -/
def actionAt (p : U ⟶ G.X) : (GroupScheme.baseChange U.hom).obj G ≅
    (GroupScheme.baseChange U.hom).obj G :=
  (GroupScheme.baseChange U.hom).mapIso θ ≪≫
    ((GroupScheme.baseChange U.hom).obj G).innerIso ((baseChangeBasePointsEquiv U.hom G).symm p)

variable [IsAffineHom G.X.hom]

/-- The full fixed subgroup, before passage to the neutral component. -/
def fixed (p : U ⟶ G.X) : SubgroupFunctor.ClosedRepresentative
    (endomorphismFixedSubgroup (actionAt θ p).hom) :=
  by
    have : IsAffineHom ((GroupScheme.baseChange U.hom).obj G).X.hom :=
      MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom U.hom inferInstance
    exact .ofIsClosedRepresentable (endomorphismFixedSubgroup_isClosedRepresentable _)

/-- Twisted conjugacy of two sections identifies their full fixed groups. -/
theorem fixed_conj (p d y : U ⟶ G.X) (hy : y * d = p * (y ≫ θ.hom.hom.hom)) :
    Nonempty ((fixed θ d).group ≅ (fixed θ p).group) := by
  let A := (GroupScheme.baseChange U.hom).obj G
  let e := baseChangeBasePointsEquiv U.hom G
  let t := (GroupScheme.baseChange U.hom).map θ.hom
  let x := e.symm y
  have he : x * e.symm d = e.symm p * (x ≫ t.hom.hom) := by
    apply e.injective
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply,
      baseChangeBasePointsEquiv_comp]
    simpa only [x, e, MulEquiv.apply_symm_apply] using hy
  have h : (A.innerIso x).hom ≫ (actionAt θ p).hom = (actionAt θ d).hom ≫ (A.innerIso x).hom := by
    change (A.innerIso x).hom ≫ t ≫ (A.innerIso (e.symm p)).hom =
      (t ≫ (A.innerIso (e.symm d)).hom) ≫ (A.innerIso x).hom
    rw [← Category.assoc, innerIso_hom_comp, Category.assoc, Category.assoc t,
      ← innerIso_mul_hom, ← innerIso_mul_hom, he]
  have hr := (fixed θ p).represents.comp_iso (A.innerIso x).symm
  rw [fixed_comap_inv (A.innerIso x).symm (actionAt θ p).hom (actionAt θ d).hom h] at hr
  exact ⟨(fixed θ d).represents.isoOfIsRepresentedBy hr⟩

omit [IsAffineHom G.X.hom] in
private theorem pull_action {T : Scheme.{u}} (a : T ⟶ U.left) (p : U ⟶ G.X) :
    let c : Over.mk (a ≫ U.hom) ⟶ U := Over.homMk a rfl
    (baseChangeCompIso U.hom a G).inv ≫ (actionAt θ (c ≫ p)).hom =
      (GroupScheme.baseChange a).map (actionAt θ p).hom ≫ (baseChangeCompIso U.hom a G).inv := by
  let c : Over.mk (a ≫ U.hom) ⟶ U := Over.homMk a rfl
  let e := baseChangeCompIso U.hom a G
  have he : e.inv ≫ (GroupScheme.baseChange (a ≫ U.hom)).map θ.hom =
      (GroupScheme.baseChange a).map ((GroupScheme.baseChange U.hom).map θ.hom) ≫ e.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact baseChangeCompIso_hom_naturality _ _ _
  let x := (baseChangeBasePointsEquiv U.hom G).symm p
  have hx : baseChangeBasePoint a _ x ≫ e.inv.hom.hom =
      (baseChangeBasePointsEquiv (a ≫ U.hom) G).symm (c ≫ p) := by
    apply (baseChangeBasePointsEquiv _ G).injective
    rw [MulEquiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    rw [baseChangeBasePointsEquiv_left, Over.comp_left, Category.assoc,
      baseChangeCompIso_inv_fst, ← Category.assoc]
    refine (congrArg (· ≫ pullback.fst G.X.hom U.hom)
      (baseChangeBasePoint_fst a ((Over.pullback U.hom).mapGrp.obj G) x)).trans ?_
    rw [Category.assoc, ← baseChangeBasePointsEquiv_left U.hom G, MulEquiv.apply_symm_apply]
    rfl
  dsimp only [actionAt, Iso.trans_hom, Functor.mapIso_hom, Over.mk_hom]
  rw [Functor.map_comp, baseChange_innerIso_hom, Category.assoc, innerIso_hom_comp,
    hx, ← Category.assoc, he, Category.assoc]
  rfl

/-- Pullback of the full group represents the fixed points at the pulled-back section. -/
theorem fixed_baseChange (a : V ⟶ U) (p : U ⟶ G.X) :
    Nonempty ((GroupScheme.baseChange a.left).obj (fixed θ p).group ≅
      (fixed θ (a ≫ p)).group) := by
  have h := Over.w a
  obtain ⟨T, ⟨⟨⟩⟩, b⟩ := V
  obtain ⟨a, r, hr⟩ := a
  change T ⟶ U.left at a
  change T ⟶ S at b
  change a ≫ U.hom = b at h
  subst b
  have hr := (fixed θ p).represents.baseChange a
  rw [← FiniteOrderFixed.endomorphismFixedSubgroup_baseChange] at hr
  let c : Over.mk (a ≫ U.hom) ⟶ U := Over.homMk a rfl
  have hs := (fixed θ (c ≫ p)).represents.comp_iso (baseChangeCompIso U.hom a G)
  rw [fixed_comap_inv (baseChangeCompIso U.hom a G) _ _ (pull_action θ a p)] at hs
  exact ⟨hr.isoOfIsRepresentedBy hs⟩

end Langlands.Stabilization.TwistedElliptic.SpecialEndpoint
