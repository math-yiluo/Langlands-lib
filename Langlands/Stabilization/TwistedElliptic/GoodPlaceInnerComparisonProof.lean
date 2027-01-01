import Langlands.Stabilization.TwistedElliptic.GoodPlaceInnerComparison
import Langlands.GroupScheme.CocycleTorsor
import Langlands.GroupScheme.Reductive.AlmostAllPlacesTorsorPoints
import Langlands.GroupScheme.AffinePointTopologicalGroup

/-! # Local triviality of the specified adjoint discrepancy -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme.Cocycle

set_option backward.isDefEq.respectTransparency false

/-- A torsor point over a new base trivializes the cocycle over any compatible cover. -/
theorem isTrivial_baseChange_of_torsor_point {S S' : Scheme.{u}}
    {G : GroupScheme S} {U X : Over S} [ModObj G.X X] (hX : IsIso (ModObj.leftSMul G.X X))
    (ξ : Cocycle G U) (u : U ⟶ X)
    (hu : ∀ {Z : Over S} (a c : Z ⟶ U), ξ.toFun a c • (c ≫ u) = a ≫ u)
    (b : S' ⟶ S) (p : Over.mk b ⟶ X) (V : Over S') (r : (Over.map b).obj V ⟶ U) :
    (ξ.baseChange b V r).IsTrivial := by
  let t (Z : Over S') : (Over.map b).obj Z ⟶ Over.mk b := Over.homMk Z.hom rfl
  let f := torsorDiff hX (t V ≫ p) (r ≫ u)
  have hf : f • (t V ≫ p) = r ≫ u := torsorDiff_smul hX _ _
  refine ⟨(baseChangePointsEquiv b G V).symm f, fun {Z} a c => ?_⟩
  apply (baseChangePointsEquiv b G _).injective
  simp only [baseChange_toFun, map_mul, map_inv, baseChangePointsEquiv_naturality,
    MulEquiv.apply_symm_apply]
  have hpt (d : Z ⟶ V) : ((Over.map b).map d ≫ r) ≫ u =
      ((Over.map b).map d ≫ f) • (t Z ≫ p) := by
    have ht : (Over.map b).map d ≫ t V = t Z := Over.OverMorphism.ext (Over.w d)
    rw [Category.assoc, ← hf, ModObj.comp_smul, ← Category.assoc, ht]
  have h := hu ((Over.map b).map a ≫ r) ((Over.map b).map c ≫ r)
  rw [hpt a, hpt c, smul_smul] at h
  have e : ξ.toFun ((Over.map b).map a ≫ r) ((Over.map b).map c ≫ r) *
      ((Over.map b).map c ≫ f) = (Over.map b).map a ≫ f :=
    (eq_torsorDiff hX h).trans (eq_torsorDiff hX rfl).symm
  rw [← e, mul_inv_cancel_right]

open Global

/-- A cocycle of a connected reductive group on a field extension of a number field
is a coboundary over almost every finite completion. -/
theorem eventually_isTrivial_baseChangePullback
    {F L : Type u} [Field F] [NumberField F] [Field L] [Algebra F L]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (ξ : Cocycle G (Over.mk (algebraBaseMap F L))) :
    ∀ᶠ v : FinitePlace F in cofinite,
      (ξ.baseChangePullback (algebraBaseMap F (FiniteCompletion F v))).IsTrivial := by
  let U := Over.mk (algebraBaseMap F L)
  let ξ' : Cocycle G U := ξ
  obtain ⟨hs, hf, _⟩ := fieldExtension_fpqc F L
  let : Surjective U.hom := hs
  let : Flat U.hom := hf
  let : IsAffine U.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of L)))
  let : Smooth G.X.hom := hG.smooth
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let X := CocycleTorsor.torsor ξ'
  let : ModObj G.X X := CocycleTorsor.modObj ξ'
  have hX : IsIso (ModObj.leftSMul G.X X) := CocycleTorsor.isIso_leftSMul ξ'
  let : Smooth X.hom := CocycleTorsor.smooth_hom ξ'
  have hp := AlmostAllPlacesTorsorPoints.eventually_nonempty_ringPoint_of_torsor F G hG X
    inferInstance (CocycleTorsor.surjective_hom ξ') inferInstance hX
  filter_upwards [hp] with v hv
  obtain ⟨p⟩ := hv
  exact isTrivial_baseChange_of_torsor_point hX ξ' (CocycleTorsor.point ξ')
    (fun a c => CocycleTorsor.toFun_smul_point ξ' a c) (algebraBaseMap F (FiniteCompletion F v))
    p _ ((Over.mapPullbackAdj _).counit.app U)

end Langlands.GroupScheme.Cocycle

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global

set_option backward.isDefEq.respectTransparency false

private def pointComparison {R : CommRingCat.{u}} {G H : GroupScheme (Spec R)}
    (e : G ≅ H) (A : CommAlgCat.{u} R) [TopologicalSpace A] :
    G.affinePoints A ≃ₜ* H.affinePoints A where
  toHomeomorph := affinePointsIsoHomeomorph e A
  map_mul' := affinePointsIsoHomeomorph_map_mul e A

local instance pointTopology {K : Type u} [Field K] [TopologicalSpace K]
    (G : GroupScheme (Spec (CommRingCat.of K))) :
    TopologicalSpace (G.affinePoints (CommAlgCat.of K K)) :=
  G.affinePointsTopologicalSpace (CommAlgCat.of K K)

/-- At almost all finite places the given inner twist descends to an identification
whose map on points is a topological group isomorphism. -/
theorem goodPlaceInnerComparison : GoodPlaceInnerComparisonStatement.{u} := by
  intro F _ _ A _ Q
  let : IsAffineHom Q.model.X.hom := Q.isQuasiSplit.isConnectedReductive.isAffineHom
  let : IsAffine Q.model.X.left := isAffine_of_isAffineHom Q.model.X.hom
  filter_upwards [Cocycle.eventually_isTrivial_baseChangePullback (L := Q.carrier)
    Q.isQuasiSplit_adjoint.isConnectedReductive Q.cocycle] with v h
  let K := FiniteCompletion F v
  let e := Q.baseChangeIsoOfTrivial K h
  let m := pointComparison e (CommAlgCat.of K K)
  let a := affinePointsBaseChangeContinuousMulEquiv F K K A
  let q := affinePointsBaseChangeContinuousMulEquiv F K K Q.model
  refine ⟨(a.trans m.symm).trans q.symm, h, fun x => ?_⟩
  change m (q (q.symm (m.symm (a x)))) = a x
  rw [q.apply_symm_apply, m.apply_symm_apply]

end Langlands.Stabilization.TwistedElliptic
